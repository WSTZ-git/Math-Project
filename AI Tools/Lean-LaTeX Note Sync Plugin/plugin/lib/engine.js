import { spawn } from 'node:child_process'

function extractJson(text) {
  const trimmed = String(text || '').trim()
  if (!trimmed) return null
  try {
    return JSON.parse(trimmed)
  } catch {
    const start = trimmed.indexOf('{')
    const end = trimmed.lastIndexOf('}')
    if (start < 0 || end <= start) return null
    try {
      return JSON.parse(trimmed.slice(start, end + 1))
    } catch {
      return null
    }
  }
}

/**
 * Run the bundled Python engine once and capture its single JSON result.
 * The engine prints diagnostics to stderr and exactly one JSON object to stdout.
 */
export function runEngine({ python, args, cwd, signal, timeoutMs = 900000 }) {
  return new Promise((resolve, reject) => {
    let child
    try {
      child = spawn(python.command, [...python.prefix, ...args], {
        cwd,
        windowsHide: true,
        stdio: ['ignore', 'pipe', 'pipe'],
      })
    } catch (error) {
      reject(error)
      return
    }
    let stdout = ''
    let stderr = ''
    let settled = false
    let killedForTimeout = false
    const finish = (fn, value) => {
      if (settled) return
      settled = true
      clearTimeout(timer)
      fn(value)
    }
    const timer = setTimeout(() => {
      killedForTimeout = true
      try {
        child.kill()
      } catch {
        /* ignore */
      }
    }, timeoutMs)
    const onAbort = () => {
      try {
        child.kill()
      } catch {
        /* ignore */
      }
    }
    signal?.addEventListener('abort', onAbort, { once: true })
    child.stdout.setEncoding('utf8')
    child.stderr.setEncoding('utf8')
    child.stdout.on('data', (chunk) => {
      stdout += chunk
    })
    child.stderr.on('data', (chunk) => {
      stderr += chunk
    })
    child.on('error', (error) => {
      signal?.removeEventListener('abort', onAbort)
      finish(reject, new Error(`无法启动 Python 引擎（${python.label}）: ${error.message}`))
    })
    child.on('close', (code, signalName) => {
      signal?.removeEventListener('abort', onAbort)
      if (killedForTimeout) {
        finish(reject, new Error(
          `leannote 引擎超时（${Math.round(timeoutMs / 1000)}s）。` +
          '构建或公理检查可能仍在运行；不得伪造检查结果。',
        ))
        return
      }
      const parsed = extractJson(stdout)
      finish(resolve, { code, signal: signalName, stdout, stderr, parsed })
    })
  })
}
