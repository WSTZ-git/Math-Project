window.__ModuleLoader__.load({
  id: '@local/dsh-task-notifier',
  factory(require) {
    const React = require('react')
    const { createElement: h, useSyncExternalStore } = React
    const NS = 'task-notifier'
    const PLUGIN_VERSION = '1.2.3'
    const TOAST_LIFETIME_MS = 15000
    const IDLE_CONFIRM_MS = 1500

    const zh = {
      titleComplete: '任务完成',
      titlePending: '需要你手动选择',
      titleIdle: '本轮已结束',
      titleStopped: '对话已停止',
      bodyComplete: '「{title}」已完成，点击打开对话。',
      bodyPending: '「{title}」正在等待你选择或确认，点击打开对话。',
      bodyIdle: '「{title}」的左侧运行标记已停止，点击打开对话。',
      bodyStopped: '「{title}」的运行已突然终止，点击打开对话。',
      open: '打开对话',
      close: '关闭提醒',
    }
    const en = {
      titleComplete: 'Task complete',
      titlePending: 'Your choice is needed',
      titleIdle: 'Turn ended',
      titleStopped: 'Conversation stopped',
      bodyComplete: '“{title}” completed. Click to open the conversation.',
      bodyPending: '“{title}” is waiting for your choice or confirmation. Click to open it.',
      bodyIdle: '“{title}” stopped running. Click to open the conversation.',
      bodyStopped: '“{title}” stopped unexpectedly. Click to open the conversation.',
      open: 'Open conversation',
      close: 'Dismiss',
    }

    const timeFormatter = new Intl.DateTimeFormat(undefined, {
      hour: '2-digit',
      minute: '2-digit',
    })

    function formatTime(at) {
      try {
        return timeFormatter.format(new Date(at))
      } catch {
        return ''
      }
    }

    function copyOf(kind, title, t) {
      if (kind === 'pending') {
        return { title: t('titlePending'), body: t('bodyPending', { title }) }
      }
      if (kind === 'stopped') {
        return { title: t('titleStopped'), body: t('bodyStopped', { title }) }
      }
      if (kind === 'idle') {
        return { title: t('titleIdle'), body: t('bodyIdle', { title }) }
      }
      return { title: t('titleComplete'), body: t('bodyComplete', { title }) }
    }

    /**
     * Small external store for the toast stack. The status watcher pushes;
     * the shell.overlay entry subscribes through useSyncExternalStore.
     */
    function createNotifier() {
      let toasts = []
      let nextId = 0
      const listeners = new Set()
      const timers = new Set()
      const emit = () => {
        for (const listener of [...listeners]) {
          try {
            listener()
          } catch (error) {
            console.error('[task-notifier] listener failed', error)
          }
        }
      }
      const dismiss = (id) => {
        const next = toasts.filter(toast => toast.id !== id)
        if (next.length === toasts.length) return
        toasts = next
        emit()
      }
      const dismissSession = (sessionId) => {
        const next = toasts.filter(toast => toast.sessionId !== sessionId)
        if (next.length === toasts.length) return
        toasts = next
        emit()
      }
      const push = (toast) => {
        const id = ++nextId
        toasts = [...toasts.slice(-2), { id, ...toast }]
        emit()
        const timer = setTimeout(() => {
          timers.delete(timer)
          dismiss(id)
        }, TOAST_LIFETIME_MS)
        timers.add(timer)
      }
      const dispose = () => {
        for (const timer of timers) clearTimeout(timer)
        timers.clear()
        listeners.clear()
        toasts = []
      }
      return {
        subscribe(listener) {
          listeners.add(listener)
          return () => listeners.delete(listener)
        },
        getSnapshot() {
          return toasts
        },
        push,
        dismiss,
        dismissSession,
        dispose,
      }
    }

    let audioContext

    function getAudioContext() {
      if (audioContext !== undefined) return audioContext
      const AudioCtor = window.AudioContext ?? window.webkitAudioContext
      if (typeof AudioCtor !== 'function') {
        audioContext = null
        return null
      }
      try {
        audioContext = new AudioCtor()
      } catch (error) {
        console.warn('[task-notifier] audio unavailable', error)
        audioContext = null
      }
      return audioContext
    }

    function unlockAudio() {
      const context = getAudioContext()
      if (context !== null && context.state === 'suspended') {
        void context.resume().catch(() => {})
      }
    }

    /** Two-note sine chime, synthesized so the plugin needs no sound asset. */
    function playChime() {
      const context = getAudioContext()
      if (context === null) return
      const schedule = () => {
        try {
          const start = context.currentTime + 0.02
          for (const [frequency, offset, duration] of [
            [880, 0, 0.18],
            [1174.66, 0.15, 0.32],
          ]) {
            const oscillator = context.createOscillator()
            const gain = context.createGain()
            oscillator.type = 'sine'
            oscillator.frequency.setValueAtTime(frequency, start + offset)
            gain.gain.setValueAtTime(0.0001, start + offset)
            gain.gain.exponentialRampToValueAtTime(0.18, start + offset + 0.02)
            gain.gain.exponentialRampToValueAtTime(0.0001, start + offset + duration)
            oscillator.connect(gain)
            gain.connect(context.destination)
            oscillator.start(start + offset)
            oscillator.stop(start + offset + duration + 0.03)
          }
        } catch (error) {
          console.warn('[task-notifier] chime failed', error)
        }
      }
      if (context.state === 'suspended') {
        context.resume().then(schedule).catch(() => {})
      } else {
        schedule()
      }
    }

    let permissionAsked = false

    function requestSystemNotificationPermission() {
      if (permissionAsked) return
      permissionAsked = true
      if (typeof Notification !== 'function' || Notification.permission !== 'default') return
      try {
        const request = Notification.requestPermission()
        if (request !== undefined && typeof request.catch === 'function') request.catch(() => {})
      } catch {
        /* Browser notifications are optional; the in-app toast remains. */
      }
    }

    function showSystemNotification(title, body, onOpen) {
      if (!document.hidden) return
      if (typeof Notification !== 'function' || Notification.permission !== 'granted') return
      try {
        const notification = new Notification(title, {
          body,
          tag: 'dsh-task-notifier',
          silent: true,
        })
        let handled = false
        const openNotification = () => {
          if (handled) return
          handled = true
          window.focus()
          onOpen()
          notification.close()
        }
        notification.onclick = openNotification
        if (typeof notification.addEventListener === 'function') {
          notification.addEventListener('click', openNotification)
        }
        setTimeout(() => { notification.close() }, TOAST_LIFETIME_MS)
      } catch (error) {
        console.warn('[task-notifier] system notification failed', error)
      }
    }

    function BellIcon() {
      return h('svg', {
        width: 18,
        height: 18,
        viewBox: '0 0 24 24',
        fill: 'none',
        'aria-hidden': true,
        style: { display: 'block' },
      },
      h('path', {
        d: 'M18 8a6 6 0 0 0-12 0c0 7-3 7-3 9h18c0-2-3-2-3-9',
        stroke: 'currentColor',
        strokeWidth: 1.8,
        strokeLinecap: 'round',
        strokeLinejoin: 'round',
      }),
      h('path', {
        d: 'M10.3 21a2 2 0 0 0 3.4 0',
        stroke: 'currentColor',
        strokeWidth: 1.8,
        strokeLinecap: 'round',
      }))
    }

    function CloseIcon() {
      return h('svg', {
        width: 14,
        height: 14,
        viewBox: '0 0 24 24',
        fill: 'none',
        'aria-hidden': true,
        style: { display: 'block' },
      },
      h('path', {
        d: 'M6 6l12 12M18 6L6 18',
        stroke: 'currentColor',
        strokeWidth: 2,
        strokeLinecap: 'round',
      }))
    }

    const stackStyle = {
      position: 'fixed',
      left: '50%',
      bottom: '84px',
      transform: 'translateX(-50%)',
      zIndex: 2147483000,
      display: 'flex',
      flexDirection: 'column',
      alignItems: 'stretch',
      gap: '8px',
      width: 'min(420px, calc(100vw - 32px))',
      pointerEvents: 'none',
      fontFamily: 'inherit',
    }

    const cardStyle = {
      pointerEvents: 'auto',
      display: 'flex',
      alignItems: 'flex-start',
      gap: '10px',
      boxSizing: 'border-box',
      width: '100%',
      padding: '11px 12px',
      borderRadius: '12px',
      background: 'var(--dsw-alias-toast-bg, #303136)',
      color: 'var(--dsw-alias-toast-label, #ffffff)',
      boxShadow: '0 9px 26px rgba(0, 0, 0, 0.28), 0 0 0 0.5px rgba(255, 255, 255, 0.10)',
      fontSize: '13px',
      lineHeight: '1.45',
      cursor: 'pointer',
      animation: 'dsh-task-notifier-in 180ms cubic-bezier(0.2, 0.8, 0.2, 1)',
    }

    const iconStyle = {
      flex: '0 0 auto',
      marginTop: '1px',
    }

    const contentStyle = {
      minWidth: 0,
      flex: '1 1 auto',
    }

    const titleStyle = {
      fontWeight: 600,
      fontSize: '13px',
    }

    const messageStyle = {
      marginTop: '2px',
      opacity: 0.92,
      overflowWrap: 'anywhere',
    }

    const metaStyle = {
      marginTop: '4px',
      fontSize: '11px',
      opacity: 0.7,
    }

    const openStyle = {
      all: 'unset',
      display: 'flex',
      alignItems: 'flex-start',
      gap: '10px',
      flex: '1 1 auto',
      minWidth: 0,
      cursor: 'pointer',
    }

    const closeStyle = {
      all: 'unset',
      flex: '0 0 auto',
      display: 'inline-flex',
      alignItems: 'center',
      justifyContent: 'center',
      width: '22px',
      height: '22px',
      marginTop: '-2px',
      marginRight: '-4px',
      borderRadius: '6px',
      color: 'inherit',
      opacity: 0.65,
      cursor: 'pointer',
    }

    const cssText = `
      @keyframes dsh-task-notifier-in {
        from { opacity: 0; transform: translateY(6px) scale(0.98); }
        to { opacity: 1; transform: translateY(0) scale(1); }
      }
      .dsh-task-notifier-card:hover {
        filter: brightness(1.06);
      }
      .dsh-task-notifier-open:focus-visible {
        outline: 2px solid var(--dsw-alias-brand-primary, #7aa2ff);
        outline-offset: 4px;
        border-radius: 8px;
      }
      .dsh-task-notifier-close:hover {
        background: var(--dsw-alias-interactive-bg-hover, rgba(255, 255, 255, 0.12));
        opacity: 1;
      }
      .dsh-task-notifier-close:focus-visible {
        outline: 2px solid var(--dsw-alias-brand-primary, #7aa2ff);
        outline-offset: 2px;
      }
      @media (prefers-reduced-motion: reduce) {
        .dsh-task-notifier-card { animation: none; }
      }
    `

    function accentOf(kind) {
      if (kind === 'pending') return 'var(--dsw-alias-state-warn-primary, #e0a23a)'
      if (kind === 'stopped') return 'var(--dsw-alias-state-error-primary, #ef6b6b)'
      if (kind === 'idle') return 'var(--dsw-alias-label-secondary, #c8c9cc)'
      return 'var(--dsw-alias-state-success-primary, #46c07a)'
    }

    function ToastCard({ item, t, dismiss, openSession }) {
      const copy = copyOf(item.kind, item.title, t)
      const handleOpen = () => {
        if (openSession(item.sessionId)) dismiss(item.id)
      }
      return h('div', {
        className: 'dsh-task-notifier-card',
        style: cardStyle,
        onClick: handleOpen,
      },
      h('button', {
        type: 'button',
        className: 'dsh-task-notifier-open',
        style: openStyle,
        title: t('open'),
        'aria-label': `${copy.title} ${copy.body} ${t('open')}`,
        onClick: (event) => {
          event.stopPropagation()
          handleOpen()
        },
      },
      h('span', { style: { ...iconStyle, color: accentOf(item.kind) } }, h(BellIcon)),
      h('div', { style: contentStyle },
        h('div', { style: titleStyle }, copy.title),
        h('div', { style: messageStyle }, copy.body),
        h('div', { style: metaStyle },
          formatTime(item.at),
          ' · v',
          PLUGIN_VERSION,
          ' · ',
          t('open'),
          ' →',
        ),
      )),
      h('button', {
        type: 'button',
        className: 'dsh-task-notifier-close',
        style: closeStyle,
        title: t('close'),
        'aria-label': t('close'),
        onClick: (event) => {
          event.stopPropagation()
          dismiss(item.id)
        },
      }, h(CloseIcon)))
    }

    function ToastStack({ notifier, t, openSession }) {
      const toasts = useSyncExternalStore(
        notifier.subscribe,
        notifier.getSnapshot,
        notifier.getSnapshot,
      )
      if (toasts.length === 0) return null
      return h('div', { style: stackStyle, 'aria-live': 'polite' },
        h('style', null, cssText),
        toasts.map(item => h(ToastCard, {
          key: item.id,
          item,
          t,
          dismiss: notifier.dismiss,
          openSession,
        })))
    }

    return {
      inject: ['slots', 'locale', 'sessions', 'uiSession', 'uiWorkspace'],
      apply(ctx) {
        ctx.effect(
          () => ctx.locale.register(NS, { zh, en }),
          'task-notifier: dictionaries',
        )
        const t = ctx.locale.bind(NS)
        const notifier = createNotifier()
        const previous = new Map()
        const timers = new Map()
        const lastNotified = new Map()

        const rowFor = (sessionId) => {
          const row = ctx.sessions.list.getSnapshot().byId[sessionId]
          if (row === undefined) return undefined
          if (row.blank || row.origin === 'subagent' || row.parentId !== undefined) return undefined
          return row
        }

        const titleFor = (sessionId, fallback) => {
          const row = ctx.sessions.list.getSnapshot().byId[sessionId]
          return row?.displayTitle || row?.title || fallback || String(sessionId)
        }

        const openSession = (sessionId) => {
          try {
            const workspace = ctx.get('uiWorkspace')
            if (workspace === undefined) throw new Error('uiWorkspace service unavailable')
            workspace.openSession(sessionId)
            void ctx.sessions.refresh().catch((error) => {
              console.warn('[task-notifier] session list refresh after open failed', error)
            })
            return true
          } catch (error) {
            console.warn('[task-notifier] openSession failed', error)
            try {
              const value = String(sessionId)
              const escaped = typeof CSS !== 'undefined' && typeof CSS.escape === 'function'
                ? CSS.escape(value)
                : value.replace(/["\\]/g, '\\$&')
              const row = document.querySelector(`[data-row-key="session:${escaped}"]`)
              if (row instanceof HTMLElement) {
                row.click()
                return true
              }
            } catch (fallbackError) {
              console.warn('[task-notifier] sidebar fallback failed', fallbackError)
            }
            return false
          }
        }

        const goalPhaseOf = (sessionId) => {
          try {
            const row = ctx.sessions.list.getSnapshot().byId[sessionId]
            const summary = row?.projectionValues?.goal
            if (summary !== undefined) return summary?.goal?.phase
          } catch (error) {
            console.warn('[task-notifier] goal summary read failed', error)
          }
          try {
            const face = ctx.sessions.binding(sessionId)?.session.projections.faceOf('goal')
            return face?.getSnapshot()?.goal?.phase
          } catch {
            return undefined
          }
        }

        const goalActive = (sessionId) => goalPhaseOf(sessionId) === 'active'

        const cancel = (sessionId) => {
          const timer = timers.get(sessionId)
          if (timer === undefined) return
          clearTimeout(timer)
          timers.delete(sessionId)
        }

        const pendingKeyOf = (status) => {
          if (status.pendingInteraction === undefined) return undefined
          const interaction = status.pendingInteraction
          return String(interaction.key ?? interaction.kind ?? 'pending')
        }

        const notify = (sessionId, kind, title, pendingKey) => {
          // A running goal continues across turns; do not distract with regular
          // turn/stop alerts. A manual choice still needs the user's attention.
          if (kind !== 'pending' && goalActive(sessionId)) return
          const now = Date.now()
          const last = lastNotified.get(sessionId)
          if (kind === 'pending') {
            if (last !== undefined && last.kind === 'pending'
              && last.pendingKey === pendingKey && now - last.at < 10000) return
          } else if (last !== undefined && now - last.at < 5000) {
            return
          }
          lastNotified.set(sessionId, { kind, at: now, pendingKey })
          notifier.push({ sessionId, kind, title, at: now })
          playChime()
          const copy = copyOf(kind, title, t)
          showSystemNotification(copy.title, copy.body, () => {
            if (openSession(sessionId)) notifier.dismissSession(sessionId)
          })
        }

        const scheduleIdleCheck = (sessionId, title) => {
          cancel(sessionId)
          const timer = setTimeout(() => {
            timers.delete(sessionId)
            const status = ctx.uiSession.sessionStatus.getSnapshot().get(sessionId)
            if (status === undefined || status.running === true) return
            if (goalActive(sessionId)) return
            const currentTitle = titleFor(sessionId, title)
            const pendingKey = pendingKeyOf(status)
            if (pendingKey !== undefined) {
              notify(sessionId, 'pending', currentTitle, pendingKey)
              return
            }
            if (status.completionUnread === true) {
              notify(sessionId, 'complete', currentTitle)
              return
            }
            notify(sessionId, 'idle', currentTitle)
          }, IDLE_CONFIRM_MS)
          timers.set(sessionId, timer)
        }

        const onStatus = () => {
          const snapshot = ctx.uiSession.sessionStatus.getSnapshot()
          const seen = new Set()
          for (const [sessionId, status] of snapshot) {
            seen.add(sessionId)
            const row = rowFor(sessionId)
            if (row === undefined) {
              previous.delete(sessionId)
              cancel(sessionId)
              continue
            }
            const pendingKey = pendingKeyOf(status)
            const next = {
              running: status.running === true,
              completionUnread: status.completionUnread === true,
              pendingKey,
              title: row.displayTitle || row.title || String(sessionId),
            }
            const prev = previous.get(sessionId)
            if (prev === undefined) {
              previous.set(sessionId, next)
              continue
            }
            let candidate
            if (pendingKey !== undefined && pendingKey !== prev.pendingKey) {
              candidate = 'pending'
            } else if (next.completionUnread && !prev.completionUnread) {
              candidate = 'complete'
            } else if (prev.running && !next.running) {
              candidate = 'idle'
            }
            if (next.running) cancel(sessionId)
            if (candidate === 'pending' || candidate === 'complete') {
              cancel(sessionId)
              notify(sessionId, candidate, next.title, pendingKey)
            } else if (candidate === 'idle') {
              scheduleIdleCheck(sessionId, next.title)
            }
            previous.set(sessionId, next)
          }
          for (const [sessionId, prev] of previous) {
            if (seen.has(sessionId)) continue
            cancel(sessionId)
            if (prev.running) notify(sessionId, 'stopped', prev.title)
            previous.delete(sessionId)
            lastNotified.delete(sessionId)
          }
        }

        ctx.effect(() => {
          const off = ctx.uiSession.sessionStatus.subscribe(onStatus)
          onStatus()

          const unlock = () => {
            unlockAudio()
            requestSystemNotificationPermission()
          }
          window.addEventListener('pointerdown', unlock, { passive: true })
          window.addEventListener('keydown', unlock)

          return () => {
            off()
            for (const timer of timers.values()) clearTimeout(timer)
            timers.clear()
            window.removeEventListener('pointerdown', unlock)
            window.removeEventListener('keydown', unlock)
            notifier.dispose()
          }
        }, 'task-notifier: terminal-state watch')

        ctx.slots.inject('shell.overlay', () => ctx.slots.register({
          name: 'shell.overlay',
          id: 'task-notifier',
          order: 100,
          locale: NS,
          inject: () => ({ notifier, openSession }),
        }, ToastStack))
      },
    }
  },
})
