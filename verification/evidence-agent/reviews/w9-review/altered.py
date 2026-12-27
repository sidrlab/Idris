#!/usr/bin/env python3
# Changes one definition of the candidate at a time and rebuilds the review modules, which must refuse it.
# Usage: altered.py DIR, where DIR has the sources and the .vo of a finished reproduce-independent.sh build.
import re, os, shutil, subprocess, sys, tempfile, concurrent.futures as cf
C = sys.argv[1]
W = tempfile.mkdtemp()
seven='ReviewSpec AdmissibleB CodecSpecB RegistrySpec ViewSpecB StatementsB T5AdmissibleB'.split()
mine=['IndependentW9','IndependentW9Unit','IndependentW9Enc','IndependentW9EncB']
M=[('Trusted w<=until','ReviewSpec','auth_from a <= w < auth_until a','auth_from a <= w <= auth_until a'),
('RevK one list','ReviewSpec','exists a, In a (auth pi ++ reg_editors g) /\\ auth_key a = k','exists a, In a (auth pi) /\\ auth_key a = k'),
('Disowned strict','ReviewSpec','(w <= w\' \\/','(w < w\' \\/'),
('KnownE drops right','ReviewSpec','(L = auth pi /\\ ec_actor (ev_core e) = rc_reviewer (rep_core rp))','(L = auth pi)'),
('AccOn no Disowned','ReviewSpec',' /\\ ~ Disowned w rp.','.'),
('ValidAcc <=','ReviewSpec','rp /\\ t < rc_exp','rp /\\ t <= rc_exp'),
('Unreviewed drops Neg','ReviewSpec','exists g, Has g /\\ ~ (exists rp, Neg g rp) /\\ ~ exists rp, ValidAcc g rp','exists g, Has g /\\ ~ exists rp, ValidAcc g rp'),
('Kept from','ReviewSpec','auth_from b = auth_from a','auth_from b <= auth_from a'),
('Part events','ReviewSpec','exists w rp, In (RowR w rp) (reg_rows g) /\\ rc_claim (rep_core rp) = d /\\','exists w rp, In (RowR w rp) (reg_rows g) /\\'),
('canonT gl','ReviewSpec','(rec_prov r) (rec_mver r) (rec_gl r)','(rec_prov r) (rec_mver r) None'),
('AT8b no Status','AdmissibleB','  Status pb (env_policy e) rv cc (env_t e) (Admitted_as (trb_st tr)) /\\\n',''),
('AT8b cap','AdmissibleB','(Nat.min (Nat.min vT vD) (q_vu q)) (trb_vu tr)','(Nat.min vT vD) (trb_vu tr)'),
('Admissible_b SX','AdmissibleB','ib_dec item = DWb (Known_a unsupported_type)','exists w, ib_dec item = DWb w'),
('First_b no prefix','StatementsB','exists x, Prefix C (row_count C) x /\\','exists k x, Prefix C k x /\\'),
('CONS4 strict','StatementsB','trb_vu tr <= tr_vu ta','trb_vu tr < tr_vu ta'),
('Stays closed','StatementsB','env_t e <= t\' < vu','env_t e <= t\' <= vu'),
('Joins no Follows','RegistrySpec','  (forall y, In y (reg_rows g) -> Follows y x) /\\\n  match','  match'),
('a_row no ppid','RegistrySpec','| a_row pi g x : reg_ppid g = policy_id pi -> Joins','| a_row pi g x : Joins'),
('Refers claim','RegistrySpec',' /\\ rc_claim (rep_core r1) = rc_claim (rep_core rp)',''),
('Formed <=exp','RegistrySpec','rc_iss c <= w < rc_exp c','rc_iss c <= w <= rc_exp c'),
('lab all pairs','ViewSpecB','compress (fun x y => if id_eq_dec x y then true else false) (map fst V)','map fst V'),
('view_t <','ViewSpecB','if tb_vu b <=? td','if tb_vu b <? td'),
('hiQ T kept','ViewSpecB','mkItemB pid (KT qr) _ => mkHiItemB pid (KT qr) None','mkItemB pid (KT qr) d => mkHiItemB pid (KT qr) (Some d)'),
('T5b_c open vu','T5AdmissibleB','env_t e < trb_vu tr <= q_vu q','env_t e < trb_vu tr < q_vu q'),
('reasons code','CodecSpecB','review_unavailable => 26 | review_negative => 27','review_unavailable => 25 | review_negative => 27'),
('sig key','CodecSpecB','  key_id pk = k /\\ verify','  key_id pk = key_id pk /\\ verify'),
('sig free tail','CodecSpecB','x = sig_bytes pk sg','(exists r, x = sig_bytes pk sg ++ r)')]
def run(i):
    n,m,a,b=M[i]; d=f'{W}/{i}'; shutil.rmtree(d,ignore_errors=True); os.makedirs(d)
    for f in os.listdir(C):
        b0=f.rsplit('.',1)[0]
        if f.endswith('.vo') and b0 not in seven + mine: os.symlink(f'{C}/{f}',f'{d}/{f}')
    for f in seven: shutil.copy(f'{C}/{f}.v',d)
    for f in mine: shutil.copy(f'{C}/{f}.v',d)
    s=open(f'{d}/{m}.v').read(); assert s.count(a)==1,(n,s.count(a)); open(f'{d}/{m}.v','w').write(s.replace(a,b))
    r='ACCEPTED'
    for f in seven+mine:
        try: q=subprocess.run(['rocq','c','-q','-w','none','-Q','.','Idris',f+'.v'],cwd=d,capture_output=True,text=True,timeout=60)
        except subprocess.TimeoutExpired: r=f'{f}: timeout'; break
        if q.returncode:
            ln=int(re.search(r'line (\d+)',q.stderr).group(1)); src=open(f'{d}/{f}.v').read().splitlines()[:ln]
            th=[x for x in src if re.match(r'\s*(Theorem|Lemma|Definition)',x)][-1].split()[1]
            r=f'{f}:{ln} in {th}'; break
    shutil.rmtree(d,ignore_errors=True); return f'{n:22} {m:14} {r}'
with cf.ThreadPoolExecutor(2) as ex:
    out = list(ex.map(run, range(len(M))))
print('\n'.join(out))
shutil.rmtree(W)
refused = [x for x in out if re.search(r'(IndependentW9\w*):\d+ in', x)]
assert len(refused) == len(M)
print('Altered definitions: %d of %d refused by the review modules' % (len(refused), len(M)))
