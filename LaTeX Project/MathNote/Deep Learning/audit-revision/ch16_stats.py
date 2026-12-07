import re, glob, collections

files = glob.glob('/home/sk2063/Math Project/LaTeX Project/MathNote/Deep Learning/contents/**/*.tex', recursive=True)
meta = ['原书', '本书', '本稿', '笔者', '译者', '重构', '补写', '原文', '新增']
ch16 = [f for f in files if 'chapter-16.tex' in f or '/Chapter-16/' in f]
print('chapter16 files:', len(ch16))
for f in sorted(ch16):
    s = open(f, encoding='utf-8').read()
    counts = {m: s.count(m) for m in meta if s.count(m)}
    print(f.split('contents/')[-1], counts)

# labels and refs
labels = {}
for f in files:
    s = open(f, encoding='utf-8').read()
    for m in re.finditer(r'\\label\{([^}]+)\}', s):
        labels.setdefault(m.group(1), []).append(f)
ch16labels = [l for l in labels if l.startswith(('chapter:ch16', 'section:ch16', 'subsection:ch16', 'definition:ch16', 'proposition:ch16', 'theorem:ch16', 'lemma:ch16', 'remark:ch16', 'figure:ch16', 'align:ch16', 'exercise:ch16', 'corollary:ch16'))]
print('ch16 labels:', len(ch16labels), 'dups:', [l for l in ch16labels if len(labels[l])>1])
# refs to ch16 from other files
for f in files:
    if f in ch16: continue
    s = open(f, encoding='utf-8').read()
    for m in re.finditer(r'\\(?:c|C)ref\{([^}]+)\}', s):
        for lab in m.group(1).split(','):
            if lab.strip().startswith(('chapter:ch16','section:ch16','subsection:ch16','definition:ch16','proposition:ch16','theorem:ch16','lemma:ch16','remark:ch16','figure:ch16','exercise:ch16')):
                print('external ref', f.split('contents/')[-1], '->', lab.strip())
