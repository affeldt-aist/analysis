From mathcomp Require Import boot order algebra finmap.
#[warning="-warn-library-file-internal-analysis"]
From mathcomp Require Import unstable.
From mathcomp Require Import boolp classical_sets functions contra cardinality.
From mathcomp Require Import filter reals ereal topology normedtype numfun
  borel_hierarchy.
From mathcomp Require Import bz_mathcomp_extra.

(**md**************************************************************************)
(* # Extensions for MathComp-Analysis                                         *)
(*                                                                            *)
(* `cplt_hull P`                                                              *)
(* : "complement hull": the relative complement of A in convex hull of A      *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(* TODO: PR? *)
Lemma setNEFin {R : numDomainType} (f : R -> R) (A : set R) :
  [set (- x)%E | x in ((EFin \o f) @` A)] = (EFin \o (\- f)%R) @` A.
Proof.
apply/seteqP; split => [_ [_/= [r Ar] <- <-]|_/= [r Ar] <-].
  by exists r.
by exists (f r)%:E => //; exists r.
Qed.

Lemma bigcap1 T (F : (set T)^nat) : \bigcap_(i < 1) F i = F 0.
Proof.
apply/seteqP; split => [x H|x H k].
  exact: H.
by rewrite /= ltnS leqn0 => /eqP ->.
Qed.

Lemma subset_setCS {R} (X A B : set R) : A `<=` X -> B `<=` X ->
  (A `<=` B) = (X `\` B `<=` X `\` A).
Proof.
move=> AX BX.
apply/propeqP; split => [|H x Ax]; first exact: setDS.
have [Xx|nBx] := pselect (X x).
  apply/not_notP => nBx.
  have /H[_] := conj Xx nBx.
  exact.
by absurd: nBx; exact: AX.
Qed.

(* TODO: put an order on `<`? *)
Lemma proper_subset_trans T (B A C : set T) : A `<` B -> B `<=` C -> A `<` C.
Proof.
move=> AB BC; rewrite properEneq; split; last first.
  by apply: subset_trans BC; exact: properW.
apply/negP => /eqP AC; subst C.
move: AB; rewrite properEneq => -[+ AB].
by move/negP; apply; exact/eqP/seteqP.
Qed.

Lemma proper_itvoo_cc {R : realFieldType} (a b c d : R) : (a < b)%O ->
  (c <= a)%O /\ (b <= d)%O -> [set` `]a, b[ ] `<` [set` `[c, d] ].
Proof.
move=> ab.
move=> [ca bd].
rewrite properEneq; split; last first.
  by apply/subset_itv; rewrite bnd_simp// ltW.
apply/negP => /eqP abcd.
pose x := (b + d) / 2.
have : `[c, d]%classic x.
  rewrite /= in_itv/= midf_le// andbT.
  by rewrite (le_trans ca)// (le_trans (ltW ab))// midf_le.
rewrite -abcd/= in_itv/= => /andP[_].
rewrite ltNge => /negP; apply.
by rewrite midf_le.
Qed.

Lemma proper_itvoo {R : realFieldType} (a b c d : R) : a < b ->
  (c <= a) /\ (b < d) \/ (c < a) /\ (b <= d) ->
  [set` `]a, b[ ] `<` [set` `]c, d[ ].
Proof.
move=> ab.
move=> [[ca bd]|[cb bd]].
  rewrite properEneq; split; last first.
    by apply/subset_itv; rewrite bnd_simp// ltW.
  apply/negP => /eqP abcd.
  pose x := (b + d) / 2.
  have : `]c, d[%classic x.
    rewrite /= in_itv/= midf_lt// andbT.
    by rewrite (le_lt_trans ca)// (lt_le_trans ab)// midf_le// ltW.
  rewrite -abcd/= in_itv/= => /andP[_].
  rewrite ltNge => /negP; apply.
  by rewrite midf_le// ltW.
rewrite properEneq; split; last first.
  by apply/subset_itv; rewrite bnd_simp// ltW.
apply/negP => /eqP abcd.
pose x := (c + a) / 2.
have : `]c, d[%classic x.
  rewrite /= in_itv/= midf_lt//=.
  by rewrite (lt_le_trans _ bd)// (lt_trans _ ab)// midf_lt//.
rewrite -abcd/= in_itv/= => /andP[+ _].
rewrite ltNge => /negP; apply.
by rewrite midf_le// ltW.
Qed.

Lemma disjoint_itv_le {R : realFieldType} (a b c d : R) : (a < b)%R -> (c < d)%R ->
  `]a, b[%classic `&` `]c, d[%classic = set0 -> (b <= c \/ d <= a)%R.
Proof.
move=> ab cd abcd.
have [bc|cb] := leP b c; [by left|right].
rewrite leNgt; apply/negP => ad.
move: abcd; rewrite -subset0.
move/(_ ((maxr a c + minr b d) / 2)); apply; split =>/=.
  rewrite in_itv /maxr /minr/=.
  case: ifPn => ac.
    case: ifPn => bd.
      rewrite (lt_le_trans ac)//= ?(midf_le (ltW _))//.
      by rewrite midf_lt//.
    rewrite (lt_le_trans ac)//= ?(midf_le (ltW _))//.
    rewrite -leNgt in bd.
    rewrite (lt_le_trans _ bd)//.
    by rewrite midf_lt//.
  rewrite -leNgt in ac.
  case: ifPn => bd.
    by rewrite !midf_lt.
  rewrite -leNgt in bd.
  rewrite midf_lt//=.
  rewrite (lt_le_trans _ bd)//.
  by rewrite midf_lt//.
rewrite in_itv /maxr /minr/=.
case: ifPn => ac.
  case: ifPn => bd.
    by rewrite midf_lt//= (le_lt_trans _ bd)// midf_le//= ltW.
  by rewrite midf_lt//= midf_lt//.
rewrite -leNgt in ac.
case: ifPn => [bd|].
  rewrite (le_lt_trans ac)//= ?midf_lt//.
  by rewrite (le_lt_trans _ bd)// midf_le// ltW.
rewrite -leNgt => bd.
by rewrite (le_lt_trans ac) midf_lt.
Qed.

Lemma set1_not_open {R : realType} (x : R) : ~ open [set x].
Proof. by rewrite openE/= interior_set1 => /(_ x); exact. Qed.

Lemma bigsetU_open {d} {T : topologicalType d} n (F : (set T)^nat) :
  (forall i, open (F i)) -> open (\big[setU/set0]_(i < n) F i).
Proof. by move=> oF; rewrite -(bigcup_mkord n F); exact: bigcup_open. Qed.

Lemma is_subset1P (T : Type) (A : set T) : is_subset1 A ->
  A = set0 \/ exists a, A = [set a].
Proof.
move=> A1.
have [|/set0P[x Ax]] := eqVneq A set0; first by left.
right; exists x.
apply/seteqP; split => [y|y ->//].
by move/A1; exact.
Qed.

Lemma is_subset1_set1 {R : pointedType} (A : set R) : A !=set0 -> is_subset1 A ->
  A = [set xget point A].
Proof.
move=> A0 A1.
case: xgetP => /= [_ -> Aget|].
  apply/seteqP; split => [x Ax/=|x/= ->//].
  exact: A1.
by case: A0 => s As /(_ s).
Qed.

Lemma is_subset1_countable {R : pointedType} (A : set R) : is_subset1 A -> countable A.
Proof.
move=> A1.
have[->//|] := eqVneq A set0.
move/set0P/is_subset1_set1/(_ A1) ->.
exact: countable1.
Qed.

Lemma image_bigcup_disjoint T U (f : T -> U) I (D : set I)
    (F : I -> set T) :
  trivIset D F -> f @` (\bigcup_(i in D) F i) = \bigcup_(i in D) f @` F i.
Proof.
move=> DS.
apply/seteqP; split => [_ [x [i Di Six <-]]|_ [i Di [x Six <-]]].
  by exists i.
by exists x => //; exists i.
Qed.

Lemma big_nat_setUP T (n : nat) (F : nat -> _) (x : T) :
  reflect (exists2 i, (i < n)%N & x \in F i) (x \in \big[setU/set0]_(0 <= i < n) F i).
Proof.
apply: (iffP idP) => [|[i Pi]]; last first.
  rewrite !inE.
  rewrite big_mkord.
  by apply: bigsetU_sup.
rewrite inE.
elim: n.
  by rewrite big_nil.
move => n IH.
rewrite big_nat_recr //=; case.
  move/IH => [k kn xFk].
  exists k => //.
  by rewrite ltnS ltnW.
move=> Fnx.
exists n => //.
by rewrite inE.
Qed.

Lemma big_ord_setUP T (n : nat) (F : 'I_n -> _) (x : T) :
  reflect (exists i, x \in F i) (x \in \big[setU/set0]_(i < n) F i).
Proof.
apply: (iffP idP) => [xFi|[i xFi]]; last first.
  move: n => [[//]|n] in i F xFi *.
  have /big_nat_setUP : (exists2 i, (i < n.+1)%N & x \in (F \o inord) i).
    by exists i => //=; rewrite inord_val.
  rewrite big_mkord /=.
  by under eq_bigr do rewrite inord_val.
move: n => [|n] in F xFi *.
  by move: xFi; rewrite big_ord0 inE.
suff: exists2 i, (i < n.+1)%N & x \in F (inord i).
  move=> [i ni] xFi'.
  by exists (inord i).
apply/big_nat_setUP.
rewrite big_mkord.
by under eq_bigr do rewrite inord_val.
Qed.

Lemma has_bound_not_subset1_inf_sup {R : realType} (S : set R) :
  has_lbound S -> has_ubound S -> ~ (is_subset1 S) ->
  inf S < sup S.
Proof.
move=> hlS hbS.
move=> /existsNP[x] /existsNP[y] /not_implyP[Sx] /not_implyP[Sy] /eqP xy.
wlog : x y Sx Sy xy / x < y.
  move=> wlg; move: xy; rewrite neq_lt => /orP[xy|yx].
    by apply: (wlg _ _ Sx Sy) => //; rewrite lt_eqF.
  by apply: (wlg _ _ Sy Sx) => //; rewrite lt_eqF.
move=> {}xy; apply: (@le_lt_trans _ _ x).
  rewrite -(inf1 x); apply: inf_le; last 2 first.
      by exists x.
    by split => //; exists x.
  move=> _ /= [_ -> <-].
  by exists (- x); split => //=; exists x.
apply: (@lt_le_trans _ _ y) => //.
rewrite -(sup1 y); apply: sup_le; last 2 first.
    by exists y.
  by split=> //; exists y.
rewrite sub1set.
rewrite inE.
by exists y.
Qed.

Lemma has_bound_inf_sup {R : realType} (A : set R) :
  has_lbound A -> has_ubound A -> (inf A <= sup A)%R.
Proof.
have [-> _ _|/set0P A0 lbA ubA] := eqVneq A set0; first by rewrite inf0 sup0.
have [|/has_bound_not_subset1_inf_sup] := pselect (is_subset1 A); last first.
  by move=> /(_ lbA ubA) /ltW.
move/is_subset1_set1 => /(_ A0) ->.
by rewrite inf1 sup1.
Qed.

(* TODO: PR *)
Lemma hasNlb_ereal_inf {R : realType} (A : set R) :
  ~ has_lbound A -> A !=set0 -> (ereal_inf (EFin @` A) = -oo)%E.
Proof.
move=> hasNlbA A0.
rewrite ereal_infEN [X in (- ereal_sup X = _)%E](_ : _ = EFin @` (-%R @` A)).
  rewrite eqEsubset; split.
  - by move=> _ [_ [r Ar <-] <-]; exists (- r)%R.
  - by move=> _ [_ [r Ar <-] <-]; exists r%:E.
rewrite hasNub_ereal_sup//.
- by rewrite -has_lb_ubN.
- exact: image_nonempty.
Qed.

(* TODO: PR *)
Lemma ereal_inf_sup {R : realType} (A : set (\bar R)) : A !=set0 ->
  (ereal_inf A <= ereal_sup A)%E.
Proof.
move=> [a Aa].
by rewrite (@le_trans _ _ a)//;
  [exact: ereal_inf_lbound|exact: ereal_sup_ubound].
Qed.

(* can be proved by bounded_closed_compact? *)
Lemma Rbounded_closed_compact {R : realType} (A : set R) :
  bounded_set A -> closed A -> compact A.
Proof.
move=> [M [Mreal normAltM]] Acl.
have Mnco : compact `[(- (M + 1)), (M + 1)] by exact: segment_compact.
apply: subclosed_compact Acl Mnco _ => v /normAltM normvleM.
suff : `|v| <= M + 1 by rewrite ler_norml.
by apply: le_trans (normvleM _ _); last by rewrite ltrDl.
Qed.

(* TODO: generalize and PR *)
Section bounded_set_lemmas.
Context {R : realFieldType}.
Implicit Types (A : set R).

Lemma bounded_has_ubound A : bounded_set A -> has_ubound A.
Proof.
move=> [bnd [_ bndA]].
exists (bnd + 1) => x Ax.
apply: ler_normlW.
apply: bndA => //.
by rewrite ltrDl.
Qed.

Lemma bounded_has_lbound A : bounded_set A -> has_lbound A.
Proof.
move=> [bnd [_ bndA]].
exists (- (bnd + 1)) => x Ax.
apply: lerNnormlW.
apply: bndA => //.
by rewrite ltrDl.
Qed.

Lemma Rbounded_setE :
  @bounded_set = [set A : set R | has_lbound A /\ has_ubound A].
Proof.
rewrite eqEsubset; split => A/=.
  by move=> /[dup]/bounded_has_lbound ? /bounded_has_ubound ?; split.
move=> [[l Al] [u Au]].
exists (maxr `|u| `|l|); split => // x ulx z Az/=.
apply/ltW.
apply: (le_lt_trans _ ulx).
rewrite ler_norml; apply/andP; split.
- suff lz : - `|l| <= z.
    rewrite /maxr; case: ifP=> // /negP/negP; rewrite -leNgt -lerN2.
    by move/le_trans; apply.
  rewrite lerNl -normrN ler_normr lerN2; apply/orP; left.
  exact: Al.
- suff zu : z <= `|u| by rewrite /maxr; case: ifP => // /ltW; apply: le_trans.
  by rewrite ler_normr; apply/orP; left; exact: Au.
Qed.

End bounded_set_lemmas.

Lemma Rcompact_boundE {R : realType} :
  @compact _ R = [set A | [/\ closed A, has_ubound A & has_lbound A]].
Proof.
rewrite eqEsubset.
split.
- move=> A; split.
  + exact: compact_closed.
  + by apply: bounded_has_ubound; exact: compact_bounded.
  + by apply: bounded_has_lbound; exact: compact_bounded.
- move=> A [cA haslbA hasubA].
  apply: Rbounded_closed_compact => //.
  by rewrite Rbounded_setE.
Qed.

Lemma ereal_le_bigmax_seq2 {R : realFieldType} {T : eqType} (r s : seq T) (F F' : T -> \bar R) :
  (forall i, i \in r -> exists2 j, j \in s & (F i <= F' j)%O) ->
  (\big[maxe/-oo%E]_(i <- r) F i <=
        \big[maxe/-oo%E]_(i <- s) F' i)%O.
Proof.
case: s => [h|r0 r1 h].
  rewrite big_nil leeNy_eq; apply/eqP.
  rewrite big_seq_cond.
  apply: bigmax_eq_id => i.
  by rewrite andbT => /(h i) -[?].
apply: le_bigmax_seq2 => //.
by exists r0; rewrite ?mem_head ?leNye.
Qed.

Lemma perm_eq_trivIset_ord {T : eqType} {n} (s1 s2 : n.-tuple (set T)) (D : set nat) :
  `I_n `<=` D -> perm_eq s1 s2 -> trivIset D (nth set0 s1) -> trivIset D (nth set0 s2).
Proof.
move=> InD s12.
apply: perm_eq_trivIset => //.
by rewrite size_tuple.
Qed.

Lemma mem_interval_le (R : realDomainType) (x y a b : R) :
  x \in `[a, b] -> y \in `[a, b] -> `|x - y| <= `|a - b|.
Proof.
rewrite !in_itv/= => /andP[ax xb] /andP[ay yb].
rewrite (@ler0_norm _ (a - b)); first by rewrite subr_le0 (le_trans ax).
rewrite opprB.
have [xy|yx] := leP x y.
  by rewrite ler0_norm ?subr_le0// opprB lerB.
by rewrite gtr0_norm ?subr_gt0// lerB.
Qed.

Section continuous_interval.
Context {R : realType} (D : set R) (f : R -> R).
Hypothesis cf : {within D, continuous f}.

Lemma is_interval_image_cc a b : `[a, b] `<=` D ->
  is_interval (f @` `[a, b]).
Proof.
have [ab abD|ba _] := leP a b; last first.
  rewrite set_itv_ge// ?bnd_simp -?ltNge// image_set0.
  exact/connected_intervalP/connected0.
move=> _ _/= -[x0 x0ab <-] [x1 x1ab <-] z /andP[fx0z zfx1].
have [x01|x10] := leP x0 x1.
  have [x xx01 fxz] : exists2 x : R, x \in `[x0, x1] & f x = z.
    apply: IVT => //.
      apply: continuous_subspaceW cf.
      by apply: subset_trans abD; apply: subset_itv;
        rewrite bnd_simp ?(itvP x0ab) ?(itvP x1ab).
    by rewrite ge_min le_max fx0z/= zfx1 orbT.
  exists x => //.
  by apply: subset_itv xx01; rewrite bnd_simp ?(itvP x0ab) ?(itvP x1ab).
have [x xx01 fxz] : exists2 x : R, x \in `[x1, x0] & f x = z.
  apply: IVT => //.
  - exact: ltW.
  - apply: continuous_subspaceW cf.
    by apply: subset_trans abD; apply: subset_itv;
      rewrite bnd_simp ?(itvP x0ab) ?(itvP x1ab).
  by rewrite ge_min le_max fx0z/= zfx1 orbT.
exists x => //.
by apply: subset_itv xx01; rewrite bnd_simp ?(itvP x0ab) ?(itvP x1ab).
Qed.

End continuous_interval.

Section cplt_hull.
Context {R : realType}.
Implicit Type (A : set R).

Definition cplt_hull A := [set` Rhull A] `\` A.

Lemma cplt_hull0 A : is_interval A -> cplt_hull A = set0.
Proof.
by move=> itvA; rewrite /cplt_hull -((is_intervalP A).1 itvA) setDv.
Qed.

Lemma cplt_hull_set0 : cplt_hull set0 = set0.
Proof. by rewrite cplt_hull0. Qed.

Lemma cplt_hullT : cplt_hull setT = set0.
Proof. by rewrite cplt_hull0. Qed.

Lemma cplt_hull_subset_Rhull A : cplt_hull A `<=` [set` Rhull A].
Proof. exact: subDsetl. Qed.

Lemma has_ubound_cplt_hull A :
  has_ubound A -> has_ubound (cplt_hull A).
Proof.
move=> /[dup]/asboolP u [ub ubAub]; exists ub => x [+ _].
have [|/=/contrapT A0] := pselect (~ (A !=set0)).
  by move/nonemptyPn ->; rewrite RhullK ?inE.
by rewrite in_itv/= u => /andP[_]/lteifW/le_trans; apply; exact: ge_sup.
Qed.

Lemma has_lbound_cplt_hull A :
  has_lbound A -> has_lbound (cplt_hull A).
Proof.
move=> /[dup]/asboolP l [lb lbAlb]; exists lb => x [+ _].
have [/= A0|] := pselect (A !=set0); last first.
  by move/set0P/negP/negbNE/eqP => ->; rewrite Rhull0 set_itvoo0.
rewrite in_itv/= l => /andP[+ _] => /lteifW; apply: le_trans; exact: lb_le_inf.
Qed.

Lemma cplt_hull_complement A : cplt_hull A `<=` ~` A.
Proof. rewrite /cplt_hull; exact: subDsetr. Qed.

(* TODO: unused *)
Lemma cplt_hull_sup A : has_ubound A -> ~ (cplt_hull A) (sup A).
Proof.
move=> ubA; rewrite /cplt_hull/= in_itv/= andC -implypN => Asup.
by move/asboolPn: (Asup); move/asboolP: (ubA) => -> -> /=; rewrite ltxx andbF.
Qed.

Lemma cplt_hull_lt_sup A :
  has_ubound A -> cplt_hull A `<=` [set x | x < sup A].
Proof.
move=> hasubA x [/= + nAx].
rewrite in_itv/=; move/andP => [_]; rewrite ifT; first by exact/asboolP.
have [/asboolP/= ?|//] := boolP `[< A (sup A)>];
by rewrite le_eqVlt => /predU1P[|//] => ?; subst.
Qed.

(* TODO: unused *)
Lemma cplt_hull_inf A :
  has_lbound A -> ~ (cplt_hull A) (inf A).
Proof.
move=> haslbA.
rewrite /cplt_hull/=.
apply/not_andP.
rewrite orpN => Ainf.
have gt_inf := inf_lb_strict haslbA Ainf.
rewrite in_itv/=.
case: ifP; move/asboolP => //= _.
move/asboolPn/negPf : Ainf => -> /=.
by rewrite ltxx.
Qed.

Lemma inf_lt_cplt_hull A :
  has_lbound A -> cplt_hull A `<=` [set x | inf A < x].
Proof.
move=> haslbA x [/= + nAx].
rewrite in_itv/=.
move/andP => [+ _]; move/asboolP : (haslbA) => ->.
have [|/asboolF -> //] := pselect (A (inf A)).
move=> /[dup]/asboolP -> AinfA/=.
rewrite le_eqVlt => /orP[|//]; move/eqP => xinfA.
by move: nAx; rewrite -xinfA.
Qed.

Lemma cplt_hullEitvoo A :
  has_ubound A -> has_lbound A ->
  cplt_hull A = `]inf A, sup A[ `&` ~` A.
Proof.
move/[dup]/cplt_hull_lt_sup => ciAsup hasubA.
move/[dup]/inf_lt_cplt_hull => ciAinf haslbA.
rewrite eqEsubset; split.
- move=> x ciA/=; split.
  + rewrite in_itv/=; apply/andP; split.
    * exact: ciAinf.
    * exact: ciAsup.
  + by move: ciA; rewrite /cplt_hull/= => -[].
rewrite /cplt_hull setDE; apply: setSI.
rewrite/Rhull.
move: hasubA haslbA => /asboolP -> /asboolP ->.
case: `[< A (inf A) >]; case: `[< A (sup A) >] => //=.
- exact: subset_itv_oo_cc.
- exact: subset_itv_oo_co.
- exact: subset_itv_oo_oc.
Qed.

Lemma cplt_hullEitvyo A :
  has_ubound A -> ~ has_lbound A ->
  cplt_hull A = `]-oo, sup A[ `&` ~` A.
Proof.
move/[dup]/cplt_hull_lt_sup => ciAsup hasubA.
move=> hasNlbA.
rewrite /cplt_hull.
rewrite /Rhull.
move/asboolP : (hasubA) => ->.
move/asboolF : (hasNlbA) => -> /=.
have [Asup|nAsup] := pselect (A (sup A)).
  move/asboolP : (Asup) => ->/=.
  rewrite -(setUitv1 true)// setDUl -[RHS]setU0; congr setU.
  rewrite setD_eq0.
  by rewrite sub1set inE.
by move/asboolF : nAsup => ->.
Qed.

Lemma cplt_hullEitvoy A :
  ~ has_ubound A -> has_lbound A ->
  cplt_hull A = `]inf A, +oo[ `&` ~` A.
Proof.
move=> hasNubA.
move/[dup]/inf_lt_cplt_hull => ciAinf haslbA.
rewrite /cplt_hull.
rewrite /Rhull.
move/asboolP : (haslbA) => ->.
move/asboolF : (hasNubA) => -> /=.
have [Ainf|nAinf] := pselect (A (inf A)).
  move/asboolP : (Ainf) => ->/=.
  rewrite -(setU1itv false)// setDUl -[RHS]set0U; congr setU.
  rewrite setD_eq0.
  by rewrite sub1set inE.
by move/asboolF : nAinf => ->.
Qed.

Lemma cplt_hull_unboundEitvoo A :
  A !=set0 -> ~ has_ubound A -> ~ has_lbound A ->
  cplt_hull A = ~` A.
Proof.
move=> [x Ax].
move=> hasNubA hasNlbA.
rewrite -setTD; congr setD.
rewrite/Rhull.
move/asboolF : hasNlbA => ->.
move/asboolF : hasNubA => ->.
exact: interval_unbounded_setT.
Qed.

Let compact_open_complement A : compact A -> open (cplt_hull A).
Proof.
move=> cpA.
have := compact_bounded cpA.
move=> -[bnd [_ bndA]].
rewrite cplt_hullEitvoo.
- exists (bnd + 1) => x Ax.
  rewrite ler_normlW//.
  apply: bndA => //.
  by rewrite ltrDl.
- exists (- (bnd + 1)) => x Ax.
  rewrite lerNnormlW//.
  apply: bndA => //.
  by rewrite ltrDl.
apply: openI => //.
apply: closed_openC.
exact: (compact_closed _ cpA).
Qed.

Lemma closed_open_cplt_hull A : closed A -> open (cplt_hull A).
Proof.
move=> cA.
have [ubA|ubA] := pselect (has_ubound A).
- have [lbA|lbA] := pselect (has_lbound A).
  + rewrite cplt_hullEitvoo//.
    by apply: openI => //; rewrite openC.
  + rewrite cplt_hullEitvyo//.
    by apply: openI => //; rewrite openC.
- have [lbA|lbA] := pselect (has_lbound A).
  + rewrite cplt_hullEitvoy//.
    by apply: openI => //; rewrite openC.
  + have [A0|/set0P/negP/negPn/eqP ->] := pselect (A !=set0).
      by rewrite cplt_hull_unboundEitvoo// openC.
    by rewrite cplt_hull_set0.
Qed.

End cplt_hull.

(* TODO: PR? *)
Section open_mem_lemmas.
Context {R : realType}.
Implicit Type (A : set R).

Lemma open_haslb_memNinf A : has_lbound A -> open A ->
  ~ (A (inf A)).
Proof.
move=> haslbA oA; rewrite -{1}((interior_id A).1 oA).
by move/(left_bounded_interior haslbA); rewrite /= ltxx.
Qed.

Lemma open_hasub_memNsup A : has_ubound A -> open A ->
  ~ (A (sup A)).
Proof.
move=> hasubA oA; rewrite -{1}((interior_id A).1 oA).
by move/(right_bounded_interior hasubA); rewrite /= ltxx.
Qed.

End open_mem_lemmas.

(* TODO: PR *)
Lemma finite_seqP_new {T : eqType} A :
  finite_set A <-> exists2 s : seq T, uniq s & A = [set` s]%fset.
Proof.
elim/eqPchoice: T => T in A *; rewrite finite_fsetP.
split=> [[X ->]|[s us ->]]; first by exists X.
by exists [fset x | x in s]%fset; apply/seteqP; split=> x /=; rewrite inE.
Qed.

(* TODO: PR ここから *)

Section closure_neitv_real.
Context {R : realType}.
Implicit Type a b : R.

Lemma subset_neitv_oocc a b c d : a < b ->
  `]a, b[ `<=` `[c, d] ->
  `[a, b] `<=` `[c, d].
Proof.
move=> ab /closureS.
rewrite -(closure_id `[c, d]%classic).1.
  exact: interval_closed.
apply: subset_trans.
by rewrite closure_itvoo.
Qed.

#[deprecated(note="use `itv_closureE` instead?")]
Lemma closure_neitv_oc a b : a < b ->
  closure `]a, b]%classic = `[a, b]%classic.
Proof.
move=> ab.
by rewrite itv_closureE// neitvE.
Qed.

#[deprecated(note="use `itv_closureE` instead?")]
Lemma closure_neitv_co a b : a < b ->
  closure `[a, b[%classic = `[a, b]%classic.
Proof.
move=> ab.
by rewrite itv_closureE// neitvE.
Qed.

#[deprecated(note="use `itv_closureE` instead?")]
Lemma closure_neitv_cc a b : a < b ->
  closure `[a, b]%classic = `[a, b]%classic.
Proof.
move=> ab; rewrite itv_closureE//.
by rewrite neitvE/= bnd_simp ltW.
Qed.

#[deprecated(note="use `itv_closureE` instead?")]
Lemma closure_neitv_bnd a b (x y : bool) : a < b ->
  closure [set` (Interval (BSide x a) (BSide y b))] = `[a, b]%classic.
Proof.
move=> ab.
rewrite itv_closureE//= neitvE/=.
by case: x; case: y => //; rewrite bnd_simp// ltW.
Qed.

Import EndlessDense EndlessDenseTopology.

#[deprecated(note="use `rinfty_itv_closureE` instead?")]
Lemma closure_neitv_rray (a : R) :
  closure `]a, +oo[%classic = `[a, +oo[%classic.
Proof.
rewrite rinfty_itv_closureE//=.
  exact: numDomain_is_endless.
exact: numField_is_dense.
Qed.

#[deprecated(note="use `linfty_itv_closureE` instead?")]
Lemma closure_neitv_lray (a : R) :
  closure `]-oo, a[%classic = `]-oo, a]%classic.
Proof.
rewrite linfty_itv_closureE//.
  exact: numDomain_is_endless.
exact: numField_is_dense.
Qed.

End closure_neitv_real.

Lemma closureN {R : realFieldType} (A : set R) r :
  closure (-%R @` A) (- r) <-> closure A r.
Proof.
split.
- rewrite /closure/= => rA B rB.
  have /rA : nbhs (- r) (-%R @` B) by rewrite nbhsNimage/=; exists B.
  move=> [_/= [[xA Ax <-]]] [y By /eqP]; rewrite eqr_opp => /eqP ?; subst y.
  by exists xA.
- rewrite /closure/= => rA B rB.
  have /rA : nbhs r (-%R @` B).
    by move: rB; rewrite nbhsNimage/= => -[C rC <-]; rewrite setNK.
  move=> [x [Ax/= [y By]]] ?; subst x.
  exists y; split => //=.
  by exists (- y) => //; rewrite opprK.
Qed.

From mathcomp Require Import interval_inference.

(* TODO: PR *)
Lemma closure_inf {R : realType} (A : set R) : A !=set0 -> has_lbound A -> closure A (inf A).
Proof.
move=> /nonemptyN A0 /has_lb_ubN lbndA.
have /closureN := closure_sup A0 lbndA.
by rewrite -/(inf A) setNK.
Qed.

Lemma compact_Rhull {R : realType} (Z : set R) : compact Z -> Z !=set0 -> Rhull Z = `[inf Z, sup Z].
Proof.
rewrite Rcompact_boundE/= => -[closedZ ubndZ lbndZ] Z0.
rewrite /Rhull !(introT (@asboolP _) _)//.
- by rewrite {1}((closure_id _).1 closedZ); exact: closure_inf.
- by rewrite {1}((closure_id _).1 closedZ); exact: closure_sup.
Qed.

(* StackExchange :
  https://math.stackexchange.com/questions/195311/
  union-of-closure-of-sets-is-the-closure-of-the-union-true-for-finite-false-for
 *)
Lemma in_mem_closedP {R : realFieldType} (x : R) (A : set R) :
  closure A x <->
  (forall U, nbhs x U -> U `&` A !=set0).
Proof.
split.
- rewrite closureEnbhs/= => H U xU.
  rewrite setIC.
  exact: H.
- move=> H.
  rewrite closureEnbhs/= => C D AC xD.
  have := H _ xD.
  rewrite setIC.
  exact: subsetI_neq0.
Qed.

Lemma closure_has_ubound {R : realFieldType} (A : set R) (f : R -> R)
  (ubfA : has_ubound [set f x | x in A]) : A !=set0 ->
  has_ubound (closure [set f x | x in A]).
Proof.
move=> A0.
case: ubfA => M fAM.
exists M => y.
move/in_mem_closedP => H.
apply/ler_addgt0Pl => /= e e0.
rewrite -lerBlDl.
have [x [yex /= [r Ar frx]]] := H (ball y e) (nbhsx_ballx _ _ e0).
rewrite leNgt; apply/negP => abs.
have : M < x.
  rewrite (lt_le_trans abs)//.
  by move: yex; rewrite /ball/= => /ltr_distlBl/ltW.
apply/negP; rewrite -leNgt -frx.
by apply fAM; by exists r.
Qed.

Lemma closure_has_lbound {R : realFieldType} (A : set R) (f : R -> R)
  (ubfA : has_lbound [set f x | x in A]) : A !=set0 ->
  has_lbound (closure [set f x | x in A]).
Proof.
move=> A0.
move/has_lb_ubN : ubfA.
rewrite image_comp.
move/closure_has_ubound => /(_ A0) H.
rewrite has_lb_ubN.
rewrite -image_comp in H.
apply: subset_has_ubound H => x /= [r fAr <-{x}].
by rewrite -closureN in fAr.
Qed.

Lemma closure_has_sup {R : realFieldType} (A : set R) (f : R -> R)
  (ubfA : has_ubound [set f x | x in A]) : A !=set0 ->
  has_sup (closure [set f x | x in A]).
Proof.
move=> A0; split.
  have : [set f x | x in A] !=set0.
    by apply: image_nonempty.
  apply: subset_nonempty.
  exact: subset_closure.
exact: closure_has_ubound.
Qed.

Lemma closure_has_inf {R : realFieldType} (A : set R) (f : R -> R)
  (ubfA : has_lbound [set f x | x in A]) : A !=set0 ->
  has_inf (closure [set f x | x in A]).
Proof.
move=> A0; split.
  have : [set f x | x in A] !=set0.
    by apply: image_nonempty.
  apply: subset_nonempty.
  exact: subset_closure.
exact: closure_has_lbound.
Qed.

Lemma sup_closure {R : realType} (A : set R) (f : R -> R) :
  A !=set0 -> has_ubound [set f x | x in closure A] ->
  sup (closure (f @` A)) = sup (f @` A).
Proof.
move=> A0 ubA.
have ubfA : has_ubound (f @` A).
  apply: subset_has_ubound ubA.
  apply: image_subset.
  exact: subset_closure.
have clfA0 : closure [set f x | x in A] !=set0.
  (* TODO: change order of arguments of subset_nonempty *)
  apply: (@subset_nonempty _ (f @` A)).
    by apply: subset_closure.
  by apply: image_nonempty.
apply/eqP; rewrite eq_le; apply/andP; split; last first.
  apply: supS.
  - by apply: image_nonempty.
  - by apply: closure_has_sup.
  - by apply: subset_closure.
set M := sup (f @` A).
apply: ge_sup => // y.
move/in_mem_closedP => H.
apply/ler_addgt0Pl => /= e e0.
rewrite -lerBlDl.
have [x [yex /= [r Ar frx]]] := H (ball y e) (nbhsx_ballx _ _ e0).
rewrite leNgt; apply/negP => abs.
have : (M < x)%R.
  rewrite (lt_le_trans abs)//.
  move: yex.
  by rewrite /ball/= => /ltr_distlBl/ltW.
apply/negP.
rewrite -leNgt -frx.
by apply: ub_le_sup => //.
Qed.

Lemma inf_closure {R : realType} (A : set R) (f : R -> R) :
  A !=set0 -> has_lbound [set f x | x in closure A] ->
  inf (closure (f @` A)) = inf (f @` A).
Proof.
move=> A0 fA; rewrite /inf; congr (- _)%R.
rewrite [in RHS]image_comp.
rewrite -[RHS]sup_closure//.
  rewrite -(image_comp _ -%R).
  apply/has_ub_lbN.
  rewrite !image_comp compA (_ : _ \o f = f )//.
  by apply/funext => x/=; rewrite opprK.
congr sup.
apply/seteqP; split.
  move=> x/= [r fAr <-{x}].
  by rewrite -image_comp closureN.
move=> x /= fAx; exists (- x)%R; last by rewrite opprK.
by  rewrite -closureN opprK image_comp.
Qed.

(* already in sequences.v as a Let *)
Lemma near_eq_lim (R : realFieldType) (f g : nat -> \bar R) :
  cvgn g -> {near \oo, f =1 g} -> limn f = limn g.
Proof.
move=> cg fg; suff: f @ \oo --> limn g by exact/cvg_lim.
by apply: cvg_trans cg; apply: near_eq_cvg; near do apply/esym.
Unshelve. all: by end_near. Qed.

(* already in sequences.v as a Let *)
Lemma lim_shift_cst (R : realFieldType) (u : (\bar R) ^nat) (l : \bar R) :
    cvgn u -> (forall n, 0 <= u n)%E -> (-oo < l)%E ->
  limn (fun x => l + u x) = l + limn u.
Proof.
move=> cu u0 hl; apply/cvg_lim => //; apply: cvgeD (cu); last first.
  exact: cvg_cst.
rewrite ltninfty_adde_def// inE (@lt_le_trans _ _ 0%E)//.
by apply: lime_ge => //; exact: nearW.
Qed.

Lemma isolatedP {d} {T : topologicalType d} (A : set T) (x : T) :
 isolated A x ->
  x \in A /\ exists2 V, open_nbhs x V & V `&` A = [set x].
Proof.
move=> [zA [V xV VAx]].
split => //.
move: xV; rewrite nbhsE/= => -[B [oB Bx] BV].
exists B => //.
  by split => //; exact: open_mem_nbhs.
apply/seteqP; split => [z [Bz Az]|].
  by rewrite -VAx; split => //; exact: BV.
move=> z/= ?; subst z.
by move/seteqP : VAx => [_ /(_ x erefl)[Vx Ax]].
Qed.

Lemma is_subset1_isolated {d} {K : numDomainType} {R : pseudoMetricType d K} (r : R) :
  isolated [set r] = [set r].
Proof.
apply/seteqP; split; first exact: isolatedS.
move=> _/= ->; split => /=.
  by rewrite inE.
exists (ball r 1) => //.
  exact: nbhsx_ballx.
rewrite setIidr// => _ ->.
exact: ballxx.
Qed.

Lemma perfect_set1 {d} {K : numDomainType} {R : pseudoMetricType d K} (r : R) :
  ~ perfect_set [set r].
Proof.
move/perfectP => -[_].
rewrite is_subset1_isolated.
move=> /eqP; apply/negP/set0P.
by exists r.
Qed.

Lemma finite_set_isolated {R : realFieldType} (P : set R) :
  finite_set P -> forall p, P p -> (isolated P) p.
Proof.
move=> /finite_seqP_new[/= s us Ps].
have [s0|s0 p Pp] := eqVneq s [::].
  by move: Ps; rewrite s0 => ->/= p; rewrite inE.
rewrite /isolated/=; split; first exact/mem_set.
have ps : p \in s by move: Pp; rewrite Ps.
have [sp|sp] := eqVneq s [:: p].
  exists setT; first exact: filterT.
  by rewrite setIidr// Ps sp/= set_cons1.
have [q qs qp] : exists2 q, q \in s & p != q.
  rewrite {Pp Ps P}.
  move: s s0 us ps sp => [//| q [_ _|h t ih us]].
    by rewrite mem_seq1 => /eqP ->; rewrite eqxx.
  rewrite !inE => /predU1P[->{p} _|/predU1P[->{p} _|pt _]].
  - exists h; first by rewrite !inE eqxx orbT.
    by move: us; rewrite -cat1s -(cat1s h) cat_uniq/= inE negb_or eq_sym => /and3P[/andP[]].
  - exists q; first by rewrite !inE eqxx.
    by move: us; rewrite -cat1s -(cat1s h) cat_uniq/= inE negb_or eq_sym => /and3P[/andP[]].
  - exists q; first by rewrite !inE eqxx.
    move: us; rewrite -cat1s cat_uniq/= inE negb_or eq_sym/= => /and3P[/andP[qh H ht ut]].
    apply/eqP => pq; move/negP : H; apply; apply/hasP; exists q.
      by rewrite -pq.
    by rewrite mem_seq1.
pose e := \big[minr/`|p - q|]_(i <- s | i != p) `|p - i|.
have e0 : 0 < e.
  apply: lt_bigmin => //.
    by rewrite normr_gt0 subr_eq0.
  move=> i ip.
  by rewrite normr_gt0 subr_eq0 eq_sym.
exists (ball p (e / 2)).
  apply: nbhsx_ballx.
  by rewrite divr_gt0//.
apply/seteqP; split=> [x|x /= px]; last first.
  split.
    rewrite px.
    apply: ballxx.
    by rewrite divr_gt0.
  by rewrite px.
move=> [].
rewrite /ball/= => px Px.
absurd_not => xp.
have : e < e / 2.
  rewrite (le_lt_trans _ px)//.
  apply: ge_bigmin_seq => //.
  by move: Px; rewrite Ps/=.
rewrite ltNge => /negP; apply.
by rewrite ler_piMr ?invf_le1 ?ler1n// ltW.
Qed.

Lemma perfect_set_infinite {R : realFieldType} (P : set R) :
  P !=set0 -> perfect_set P -> infinite_set P.
Proof.
move=> P0 psP finP.
have isoP : isolated P = set0 by move/perfectP : psP => -[].
case: P0 => p Pp.
apply/eqP : isoP.
apply/set0P; exists p.
exact: finite_set_isolated.
Qed.

Section move_to_realfun.
Context {R : realType}.

Lemma continuous_nondecreasing_image_itvoo (a b : R) (f : R -> R) :
  {within `[a, b], continuous f} ->
  {in `]a, b[ &, {homo f : x y / (x <= y)%O}} ->
  f @` `]a, b[%classic `<=` `[f a, f b]%classic.
Proof.
move=> cf ndf x/= [r rab] <-{x}.
move: rab; rewrite in_itv/= => /andP[ar rb].
have [cabf fa fb] := (continuous_within_itvccP f (lt_trans ar rb)).1 cf.
rewrite in_itv/=; apply/andP; split.
  move: (fa) => /cvg_lim <-//.
  apply: limr_le.
  - apply/cvg_ex; exists (f a).
    exact: fa.
  - near=> a0.
    apply: ndf.
    + rewrite in_itv/=; apply/andP; split => //.
      rewrite (le_lt_trans _ rb)//.
      by near: a0; exact: nbhs_right_le.
    + by rewrite in_itv/= ar.
    + by near: a0; apply: nbhs_right_le.
move: (fb) => /cvg_lim <-//.
apply: limr_ge.
- apply/cvg_ex; exists (f b).
  exact: fb.
- near=> b0.
  apply: ndf.
  + by rewrite in_itv/= ar.
  + rewrite in_itv/=; apply/andP; split => //.
    by rewrite (lt_trans ar).
  + by near: b0; apply: nbhs_left_ge.
Unshelve. all: by end_near. Qed.

Lemma continuous_nondecreasing_image_itvcc (a b : R) (f : R -> R) :
  a <= b ->
  {within `[a, b], continuous f} ->
  {in `[a, b] &, {homo f : x y / (x <= y)%O}} ->
  f @` `[a, b] `<=` `[f a, f b]%classic.
Proof.
move=> ab cf ndf x/= [r +] <-{x}.
rewrite in_itv/= => /andP[].
rewrite le_eqVlt => /predU1P[ar rb|ar].
  by rewrite in_itv/= ar lexx/= ndf// ?in_itv/= ar lexx ?andbT.
rewrite le_eqVlt => /predU1P[rb|rb].
  by rewrite in_itv/= rb lexx/= ndf// ?in_itv//= lexx ?andbT.
apply: continuous_nondecreasing_image_itvoo => //.
  by move=> x y xab yab; apply: ndf => //; exact: subset_itv_oo_cc.
by exists r => //=; rewrite in_itv/= ar.
Qed.

Lemma continuous_in_nondecreasing_oo_cc (a b : R) (f : R -> R) : a < b ->
  {within `[a, b] , continuous f} ->
  {in `]a, b[ &, {homo f : x y / (x <= y)%O}} ->
  {in `[a, b] &, {homo f : x y / (x <= y)%O}}.
Proof.
move=> ab cf ndf.
have [cf' fxa fxb] := (continuous_within_itvccP f ab).1 cf.
move=> r x.
rewrite !in_itv/=.
have faz z : a < z -> z <= b -> f a <= f z.
  move=> az zb.
  move : (fxa) => /cvg_lim => <-//.
  apply: limr_le.
    by apply: cvgP fxa.
  near=> y.
  have yab : y \in `]a, b[ by rewrite in_itv/=; apply/andP.
  move: zb; rewrite le_eqVlt; move/predU1P => [-> |zb].
    move: (fxb) => /cvg_lim <-//.
    apply: limr_ge.
      by apply: cvgP fxb.
    near=> b0.
    have b0ab : b0 \in `]a, b[ by rewrite in_itv/=; apply/andP.
    apply: ndf => //.
    by near: b0; apply: nbhs_left_ge.
  apply: ndf => //.
    by rewrite in_itv/= az zb.
  by near: y; apply: nbhs_right_le.
have fzb z : a < z -> z < b -> f z <= f b.
  move=> az zb.
  move: (fxb) => /cvg_lim <-//.
  apply: limr_ge.
    by apply: cvgP fxb.
  near=> y.
  have yab : y \in `]a, b[ by rewrite in_itv/=; apply/andP.
  apply: ndf => //; first by rewrite ?in_itv/=; apply/andP.
  by near: y; apply: nbhs_left_ge.
move => /andP[]; rewrite le_eqVlt => /predU1P[<- |].
  move=> _ /andP[_]; rewrite le_eqVlt => /predU1P[-> _|xb].
    exact: faz.
  rewrite le_eqVlt => /predU1P[-> //| ax].
  by apply: faz; rewrite ?ltW.
move=> ar _ /andP[_]; rewrite 2!le_eqVlt=> /predU1P[-> |xb] /predU1P[-> |rx]//.
  by apply: fzb.
have ax : a < x by apply: lt_trans rx.
have rb : r < b by apply: lt_trans xb.
by apply: ndf => //; rewrite ?ltW ?in_itv/= ?ar ?ax.
Unshelve. all: by end_near. Qed.

Lemma continuous_nondecreasing_image_itvoo_itv (a b : R) (f : R -> R) : a < b ->
  {within `[a, b] , continuous f} ->
  {in `]a, b[ &, {homo f : x y / (x <= y)%O}} ->
  exists b0 b1,
    f @` `]a, b[%classic =
    [set x | x \in Interval (BSide b0 (f a)) (BSide b1 (f b))].
Proof.
move=> ab cf ndf.
have ndfcc := continuous_in_nondecreasing_oo_cc ab cf ndf.
have [cf' fxa fxb] := (continuous_within_itvccP f ab).1 cf.
have lefab y : f a <= y -> y <= f b -> minr (f a) (f b) <= y <= maxr (f a) (f b).
  by move=> fax xfb; rewrite ge_min fax /= le_max xfb orbT.
have ge_fa x : a < x -> x < b -> f a <= f x.
  by move=> ax xb; apply: ndfcc;  rewrite ?in_itv/= ?lexx ?ltW.
have le_fb x : a < x -> x < b -> f x <= f b.
  by move=> ax xb; apply: ndfcc;  rewrite ?in_itv/= ?lexx ?ltW.
have Hfa : (\forall x \near a^'+, f x = f a)
      <-> exists2 x : R, x \in `]a, b[ & f x = f a.
  split; [move=> fa|move=> [r /[dup]rab + fra]; rewrite in_itv/= => /andP[ra _]].
    near a^'+ => a0.
    exists a0; first by rewrite in_itv/=; apply/andP.
    by near: a0; apply: filterS fa => ? ->.
  near=> a0.
  apply/eqP; rewrite eq_le; apply/andP; split; last exact: ge_fa.
  rewrite -fra.
  apply: ndf => //; first by rewrite in_itv/=; apply/andP.
  by near: a0; apply: nbhs_right_le.
have Hfb: (\forall x \near b^'-, f x = f b)
    <-> exists2 x : R, x \in `]a, b[ & f x = f b.
  split; [move=> fb|move=> [r /[dup]rab + frb]; rewrite in_itv/= => /andP[_ rb]].
    near b^'- => b0.
    exists b0; first by rewrite in_itv/=; apply/andP.
    by near: b0; apply: filterS fb => ? ->.
  near=> b0.
  apply/eqP; rewrite eq_le ; apply/andP; split; first by apply: le_fb.
  rewrite -frb.
  apply: ndf => //; first by rewrite ?in_itv/=; exact/andP.
  by near: b0; apply: nbhs_left_ge.
have [fa|fa] := pselect (\forall x \near a^'+, f x = f a).
  have [fb|fb] := pselect (\forall x \near b^'-, f x = f b).
  - exists true, false; apply/seteqP; split => [x/=|y].
        move=> [r]; rewrite in_itv/= => /andP[ar rb] <-{x}.
        by rewrite in_itv/=; apply/andP; split; [apply: ge_fa|apply: le_fb].
      rewrite /= in_itv/= => /andP[fay yfb].
      have [r] := (IVT (ltW ab) cf (lefab y fay yfb)).
      rewrite in_itv => /= /andP[].
      rewrite !le_eqVlt => /predU1P[<-{r} _ {fay} <- |ar /predU1P[/[swap] <- -> |rb <-]];
      [exact/Hfa
      |exact/Hfb
      |by exists r; rewrite // in_itv/= ar rb].
  - exists true, true; apply/seteqP; split => [x/=|y].
        move=> [r /[dup]rab]; rewrite in_itv/= => /andP[ar rb] <-{x}.
        rewrite in_itv/=; apply/andP; split; first exact: ge_fa.
        rewrite lt_neqAle; apply/andP; split; last exact: le_fb.
        apply/negP => /eqP fyb.
        move/Hfb : fb; apply.
        by exists r.
      rewrite /= in_itv/= => /andP[fay yfb].
      have [r] := (IVT (ltW ab) cf (lefab y fay (ltW yfb))).
      rewrite in_itv => /= /andP[].
      rewrite !le_eqVlt => /predU1P[<- _ {fay} <- |ar /predU1P[rb frx|rb fxr]];
      [exact/Hfa
      |by subst y r; rewrite ltxx in yfb
      |by exists r; rewrite // in_itv/= ar rb].
  have [fb|fb] := pselect (\forall x \near b^'-, f x = f b).
  - exists false; exists false; apply/seteqP; split => [x/=|y].
      move=> [r /[dup]rab +]; rewrite in_itv/= => /andP[ar rb] <-{x}.
      rewrite in_itv/=; apply/andP; split; last exact: le_fb.
        rewrite lt_neqAle; apply/andP; split; last exact: ge_fa.
        apply/negP => /eqP far.
        move/Hfa : fa; apply.
        by exists r.
      rewrite /=in_itv/= => /andP[fay yfb].
      have [r] := (IVT (ltW ab) cf (lefab y (ltW fay) yfb)).
      rewrite in_itv => /= /andP[].
      rewrite !le_eqVlt; move/predU1P => [ar _ frx|ar /predU1P[-> <- |rb <-]];
      [by subst y r; rewrite ltxx in fay
      |exact/Hfb
      |by exists r; rewrite // in_itv/= ar rb].
  - exists false; exists true.
      rewrite eqEsubset; split => [|y].
        move=> _ /= [x /[dup]xab + <-]; rewrite in_itv/= => /andP[ax xb].
        rewrite in_itv/=; apply/andP; split.
          rewrite lt_neqAle; apply/andP; split; last exact: ge_fa.
          apply/negP => /eqP fafx.
          move/Hfa : fa; apply.
          by exists x.
        rewrite lt_neqAle; apply/andP; split; last exact: le_fb.
        apply/negP => /eqP fxfb.
        move/Hfb : fb; apply.
        by exists x.
      rewrite /= in_itv/= => /andP[fay yfb].
      have [r] := (IVT (ltW ab) cf (lefab y (ltW fay) (ltW yfb))).
      rewrite in_itv => /= /andP[].
      rewrite !le_eqVlt => /predU1P[<-{r} _ faeqy|ar /predU1P[rb freqy|rb <-]];
      [by rewrite faeqy ltxx in fay
      |by subst r y; rewrite ltxx in yfb
      |by exists r; rewrite // in_itv/= ar rb].
Unshelve. all: by end_near. Qed.

End move_to_realfun.
