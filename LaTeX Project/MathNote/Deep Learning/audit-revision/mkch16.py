import glob, re, os

out = []
for i in range(451, 483):
    path = f'/tmp/dlpages/p{i}.txt'
    with open(path, encoding='utf-8') as f:
        lines = f.read().split('\n')
    # pages are stored bottom-to-top; reverse to reading order
    lines = lines[::-1]
    txt = '\n'.join(lines).strip()
    out.append(f'===== PAGE {i} =====\n{txt}\n')

with open('/tmp/dlpages/ch16.txt', 'w', encoding='utf-8') as f:
    f.write('\n'.join(out))
print(os.path.getsize('/tmp/dlpages/ch16.txt'))
