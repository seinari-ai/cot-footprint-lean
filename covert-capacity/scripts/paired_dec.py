"""Exploratory paired decoder contrasts, with exact two-sided McNemar tests."""
import json
from analysis import OUT, ITEM
from decoder import mci
from score_confirm import paired


def main():
    predictions = json.loads((OUT/'decoder_predictions.json').read_text())
    index = {(r['cell'],r['id']):r for r in predictions}
    assert len(index)==len(predictions)
    pairs = {}
    for (cell,i), hide in index.items():
        if '|parts_hide|' not in cell:
            continue
        ordinary = index.get((cell.replace('|parts_hide|','|parts|'),i))
        if ordinary:
            truth = ''.join(map(str, ITEM[i]['bits']))
            pairs.setdefault(cell,[]).append((ordinary['guess']==truth, hide['guess']==truth,
                                              hide['score']-ordinary['score']))
    out = {}
    for cell, rows in pairs.items():
        o, h, scores = zip(*rows)
        result = paired(o,h)
        result['recovery'] = result.pop('difference')
        result['score'] = mci(scores)
        out[cell] = result
        print(cell, result)
    (OUT/'paired_dec.json').write_text(json.dumps(out,indent=1,allow_nan=False)+'\n')


if __name__=='__main__':
    main()
