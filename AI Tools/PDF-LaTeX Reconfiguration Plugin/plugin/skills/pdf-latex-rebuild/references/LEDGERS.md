# 台账字段（audit/*.csv）

所有台账由 `check.py audit record` 写入：字段缺失、状态非法、外键不存在、引文回验失败都会被拒绝。
不要手工编辑 CSV；确需修正时用 `record replace=true` 保留审计轨迹。

通用自动列：

| 列 | 含义 |
|---|---|
| `source_sha256` | 写入时的原书 PDF SHA-256；用于识别过期证据 |
| `recorded_at` | 写入时间（ISO） |
| `quote_status` | 引文回验结果：`PASS` / `UNVERIFIED_NO_TEXT`（仅带图像证据的扫描页） |
| `quote_score` | 规范化逐字匹配的相似度；`PASS` 时通常为 1.0 |
| `page_text_sha256` | 对应物理页文本哈希；页文本变化即失效 |

## `requirements` → `audit/requirements.csv`

- 主键：`req_id`
- 状态允许值：`PASS`、`FAIL`、`BLOCKED`、`NOT_CHECKED`、`N/A`

| 列 | 必填 | 说明 |
|---|---|---|
| `req_id` | 是 | |
| `section` | 是 | |
| `requirement` | 是 | |
| `applies_when` |  | |
| `method` | 是 | |
| `pass_criteria` | 是 | |
| `evidence_path` |  | |
| `status` | 是 | |
| `note` |  | |
| `source_sha256` |  | |
| `recorded_at` |  | |

## `coverage` → `audit/source-coverage.csv`

- 主键：`page`
- 状态允许值：`PASS`、`FAIL`、`BLOCKED`、`NOT_CHECKED`、`N/A`

| 列 | 必填 | 说明 |
|---|---|---|
| `page` | 是 | |
| `printed_page` |  | |
| `page_type` | 是 | |
| `content_summary` | 是 | |
| `object_ids` |  | |
| `target_file` |  | |
| `final_pdf_page` |  | |
| `evidence` |  | |
| `status` | 是 | |
| `note` |  | |
| `source_sha256` |  | |
| `recorded_at` |  | |

## `objects` → `audit/objects.csv`

- 主键：`object_id`
- 状态允许值：`PASS`、`FAIL`、`BLOCKED`、`NOT_CHECKED`、`N/A`
- 引文回验：`excerpt`（物理页 `physical_page`）——必须是该页逐字原文，否则拒绝写入。

| 列 | 必填 | 说明 |
|---|---|---|
| `object_id` | 是 | |
| `physical_page` | 是 | |
| `printed_page` |  | |
| `region` |  | |
| `chapter` | 是 | |
| `section` |  | |
| `orig_type` | 是 | |
| `orig_number` |  | |
| `orig_name` |  | |
| `excerpt` | 是 | |
| `parent_id` |  | |
| `target_file` | 是 | |
| `target_env` | 是 | |
| `label` | 是 | |
| `status` | 是 | |
| `evidence` |  | |
| `quote_status` |  | |
| `quote_score` |  | |
| `page_text_sha256` |  | |
| `source_sha256` |  | |
| `recorded_at` |  | |

## `semantic` → `audit/semantic-structure.csv`

- 主键：`segment_id`
- 状态允许值：`PASS`、`FAIL`、`BLOCKED`、`NOT_CHECKED`、`N/A`
- 引文回验：`src_excerpt`（物理页 `physical_page`）——必须是该页逐字原文，否则拒绝写入。

| 列 | 必填 | 说明 |
|---|---|---|
| `segment_id` | 是 | |
| `source_object_id` |  | |
| `physical_page` | 是 | |
| `region` |  | |
| `src_excerpt` | 是 | |
| `semantic_role` | 是 | |
| `basis` | 是 | |
| `target_object_ids` |  | |
| `target_env` | 是 | |
| `parent_object` |  | |
| `invented_title` |  | |
| `orig_number` |  | |
| `translated_number` |  | |
| `label` |  | |
| `status` | 是 | |
| `evidence` |  | |
| `quote_status` |  | |
| `quote_score` |  | |
| `page_text_sha256` |  | |
| `source_sha256` |  | |
| `recorded_at` |  | |

## `xrefs` → `audit/xrefs.csv`

- 主键：`xref_id`
- 状态允许值：`PASS`、`FAIL`、`BLOCKED`、`NOT_CHECKED`、`N/A`
- 引文回验：`source_excerpt`（物理页 `physical_page`）——必须是该页逐字原文，否则拒绝写入。

| 列 | 必填 | 说明 |
|---|---|---|
| `xref_id` | 是 | |
| `source_file` | 是 | |
| `source_line` | 是 | |
| `physical_page` |  | |
| `region` |  | |
| `source_excerpt` | 是 | |
| `target_object_id` | 是 | |
| `target_label` | 是 | |
| `command` | 是 | |
| `display_text` |  | |
| `pdf_page` |  | |
| `pdf_region` |  | |
| `expected_anchor` |  | |
| `check_source` | 是 | |
| `check_definition` | 是 | |
| `check_display` | 是 | |
| `check_jump` | 是 | |
| `status` | 是 | |
| `evidence` |  | |
| `quote_status` |  | |
| `quote_score` |  | |
| `page_text_sha256` |  | |
| `source_sha256` |  | |
| `recorded_at` |  | |

## `figures` → `audit/figures.csv`

- 主键：`figure_id`
- 状态允许值：`PASS`、`FAIL`、`BLOCKED`、`NOT_CHECKED`、`N/A`

| 列 | 必填 | 说明 |
|---|---|---|
| `figure_id` | 是 | |
| `physical_page` | 是 | |
| `orig_number` |  | |
| `page_size` |  | |
| `cropbox` |  | |
| `rotation` |  | |
| `coord_convention` |  | |
| `bbox` | 是 | |
| `dpi` | 是 | |
| `keep_elements` |  | |
| `exclude_elements` |  | |
| `orig_caption` |  | |
| `zh_caption` |  | |
| `png_path` | 是 | |
| `png_sha256` | 是 | |
| `final_pdf_page` |  | |
| `visual_check` | 是 | |
| `status` | 是 | |
| `evidence` |  | |
| `source_sha256` |  | |
| `recorded_at` |  | |

## `pdf_pages` → `audit/pdf-pages.csv`

- 主键：`page`
- 状态允许值：`PASS`、`FAIL`、`BLOCKED`、`NOT_CHECKED`、`N/A`

| 列 | 必填 | 说明 |
|---|---|---|
| `page` | 是 | |
| `pdf_sha256` | 是 | |
| `render_path` | 是 | |
| `source_objects` |  | |
| `observation` | 是 | |
| `issues` |  | |
| `status` | 是 | |
| `evidence` |  | |
| `source_sha256` |  | |
| `recorded_at` |  | |

## `issues` → `audit/issues.csv`

- 主键：`issue_id`
- 状态允许值：`OPEN`、`CLOSED`、`BLOCKED`、`N/A`

| 列 | 必填 | 说明 |
|---|---|---|
| `issue_id` | 是 | |
| `physical_page` |  | |
| `region` |  | |
| `kind` | 是 | |
| `description` | 是 | |
| `attempts` | 是 | |
| `evidence` |  | |
| `status` | 是 | |
| `resolution` |  | |
| `source_sha256` |  | |
| `recorded_at` |  | |

## `proofs` → `audit/proof-completion.csv`

- 主键：`task_id`
- 状态允许值：`PASS`、`FAIL`、`BLOCKED`、`NOT_CHECKED`、`N/A`

| 列 | 必填 | 说明 |
|---|---|---|
| `task_id` | 是 | |
| `parent_object` | 是 | |
| `physical_page` |  | |
| `orig_state` | 是 | |
| `goal` | 是 | |
| `target_env` | 是 | |
| `target_location` | 是 | |
| `dependencies` |  | |
| `complete` | 是 | |
| `round1` | 是 | |
| `round2` | 是 | |
| `round3` | 是 | |
| `findings` |  | |
| `fixes` |  | |
| `status` | 是 | |
| `evidence` |  | |
| `source_sha256` |  | |
| `recorded_at` |  | |

## `conditions` → `audit/condition-analysis.csv`

- 主键：`condition_id`
- 状态允许值：`PASS`、`FAIL`、`BLOCKED`、`NOT_CHECKED`、`N/A`
- 引文回验：`orig_text`（物理页 `physical_page`）——必须是该页逐字原文，否则拒绝写入。

| 列 | 必填 | 说明 |
|---|---|---|
| `condition_id` | 是 | |
| `parent_object` | 是 | |
| `physical_page` |  | |
| `orig_text` | 是 | |
| `zh_text` | 是 | |
| `explicit_or_inherited` | 是 | |
| `category` | 是 | |
| `motivation` | 是 | |
| `role` | 是 | |
| `used_in` |  | |
| `necessity` | 是 | |
| `counterexample` |  | |
| `remark_location` | 是 | |
| `status` | 是 | |
| `evidence` |  | |
| `quote_status` |  | |
| `quote_score` |  | |
| `page_text_sha256` |  | |
| `source_sha256` |  | |
| `recorded_at` |  | |

## `supplements` → `audit/supplements.csv`

- 主键：`supplement_id`
- 状态允许值：`PASS`、`FAIL`、`BLOCKED`、`NOT_CHECKED`、`N/A`

| 列 | 必填 | 说明 |
|---|---|---|
| `supplement_id` | 是 | |
| `parent_object` | 是 | |
| `location` | 是 | |
| `kind` | 是 | |
| `basis` | 是 | |
| `external_source` |  | |
| `history` |  | |
| `status` | 是 | |
| `source_sha256` |  | |
| `recorded_at` |  | |

## `dependencies` → `audit/proof-dependencies.csv`

- 主键：`edge_id`
- 状态允许值：`PASS`、`FAIL`、`BLOCKED`、`NOT_CHECKED`、`N/A`

| 列 | 必填 | 说明 |
|---|---|---|
| `edge_id` | 是 | |
| `from_id` | 是 | |
| `to_id` | 是 | |
| `kind` | 是 | |
| `acyclic` | 是 | |
| `evidence` |  | |
| `status` | 是 | |
| `source_sha256` |  | |
| `recorded_at` |  | |

## `hardcoded` → `audit/hardcoded-refs.csv`

- 主键：`hit_id`
- 状态允许值：`PASS`、`FAIL`、`BLOCKED`、`NOT_CHECKED`、`N/A`

| 列 | 必填 | 说明 |
|---|---|---|
| `hit_id` | 是 | |
| `source_file` | 是 | |
| `source_line` | 是 | |
| `text` | 是 | |
| `classification` | 是 | |
| `target_object_id` |  | |
| `evidence` |  | |
| `status` | 是 | |
| `source_sha256` |  | |
| `recorded_at` |  | |

## `waivers` → `audit/waivers.csv`

- 主键：`rule_id`
- 状态允许值：`PASS`、`FAIL`、`BLOCKED`、`NOT_CHECKED`、`N/A`

| 列 | 必填 | 说明 |
|---|---|---|
| `rule_id` | 是 | |
| `file` |  | |
| `line` |  | |
| `reason` | 是 | |
| `status` | 是 | |
| `recorded_at` |  | |
| `source_sha256` |  | |

## 引文回验覆盖

以下台账的引文必须逐字来自原页：`objects`、`semantic`、`xrefs`、`conditions`。
扫描页（无文本层）无法自动回验，记录必须附 `evidence` 页面图像路径，状态为 `UNVERIFIED_NO_TEXT`；这不等于 PASS，交付时须在 DELIVERY-NOTES 中列出。
