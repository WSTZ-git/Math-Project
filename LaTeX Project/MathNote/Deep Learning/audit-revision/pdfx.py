import sys, pymupdf
PDF = '/mnt/d/Data/Mathematics Materials/深度学习 基础与概念 ([英] 克里斯托弗・毕晓普, [英] 休・毕晓普 著, 邹欣, 阮思捷, 刘志毅, 王树良 译) (Z-Library).pdf'
doc = pymupdf.open(PDF)
a, b = int(sys.argv[1]), int(sys.argv[2])
for p in range(a, b + 1):
    page = doc[p - 1]
    print(f'===== p{p} =====')
    blocks = page.get_text('blocks')
    blocks.sort(key=lambda blk: (round(blk[1], 0), blk[0]))
    for blk in blocks:
        txt = blk[4].strip()
        if txt:
            print(txt)
