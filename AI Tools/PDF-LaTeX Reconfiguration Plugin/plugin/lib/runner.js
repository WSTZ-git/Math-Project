import path from 'node:path'

const WSL_UNC = /^\\\\wsl(?:\.localhost|\$)\\([^\\/]+)[\\/](.*)$/i
const WINDOWS_DRIVE = /^([A-Za-z]):[\\/](.*)$/
const WSL_MOUNT = /^\/mnt\/([A-Za-z])\/(.*)$/

export function toWslPath(value) {
  const text = String(value)
  const unc = WSL_UNC.exec(text)
  if (unc) return `/${unc[2].replace(/\\/g, '/')}`
  const drive = WINDOWS_DRIVE.exec(text)
  if (drive) return `/mnt/${drive[1].toLowerCase()}/${drive[2].replace(/\\/g, '/')}`
  if (text.startsWith('/')) return text
  return null
}

export function fromWslPath(value, distro) {
  const text = String(value)
  const mount = WSL_MOUNT.exec(text)
  if (mount) {
    return `${mount[1].toUpperCase()}:\\${mount[2].replace(/\//g, '\\')}`
  }
  if (text.startsWith('/')) {
    return `\\\\wsl.localhost\\${distro}\\${text.replace(/\//g, '\\').replace(/^\\+/, '')}`
  }
  return text
}

/**
 * Decide whether the requested project root lives in WSL (UNC/Linux path or the
 * `wsl` runner override) and produce the path the engine must receive.
 * The user always chooses the root; nothing here invents a directory.
 */
export function detectTarget(settings, requested, fallbackCwd) {
  const raw = (typeof requested === 'string' && requested.trim()) ||
    (typeof fallbackCwd === 'string' && fallbackCwd.trim()) ||
    process.cwd()
  const absolute = path.isAbsolute(raw) ? raw : path.resolve(raw)
  const runner = settings.runner || 'auto'
  const unc = WSL_UNC.exec(absolute)
  if (unc) {
    if (runner === 'local') {
      throw new Error('root 是 WSL 路径，但插件 runner=local；请改 runner=auto/wsl，或选择 Windows 目录。')
    }
    return {
      mode: 'wsl',
      distro: settings.wslDistro || unc[1],
      nativeRoot: `/${unc[2].replace(/\\/g, '/')}`,
      displayRoot: absolute,
    }
  }
  if (absolute.startsWith('/')) {
    if (runner === 'local') {
      throw new Error('root 是 Linux 路径，但插件 runner=local；请改 runner=auto/wsl。')
    }
    return {
      mode: 'wsl',
      distro: settings.wslDistro || 'Ubuntu',
      nativeRoot: absolute,
      displayRoot: fromWslPath(absolute, settings.wslDistro || 'Ubuntu'),
    }
  }
  if (runner === 'wsl') {
    const nativeRoot = toWslPath(absolute)
    if (!nativeRoot) throw new Error(`无法把 Windows 路径转换为 WSL 路径: ${absolute}`)
    return {
      mode: 'wsl',
      distro: settings.wslDistro || 'Ubuntu',
      nativeRoot,
      displayRoot: absolute,
    }
  }
  return { mode: 'local', distro: null, nativeRoot: absolute, displayRoot: absolute }
}

/** Convert one user-supplied path argument into the engine's native namespace. */
export function modePath(target, value, { allowRelative = true } = {}) {
  if (value === undefined || value === null || value === '') return value
  const text = String(value)
  if (target.mode === 'wsl') {
    if (text.startsWith('/')) return text
    const wsl = toWslPath(text)
    if (wsl) return wsl
    if (!allowRelative) throw new Error(`无法解析路径: ${text}`)
    const base = target.nativeRoot.replace(/\/+$/, '')
    return `${base}/${text.replace(/\\/g, '/').replace(/^\.\//, '')}`
  }
  return path.isAbsolute(text) ? text : path.join(target.nativeRoot, text)
}

export function wslCwd(target, isInit) {
  return isInit ? '/tmp' : target.nativeRoot
}
