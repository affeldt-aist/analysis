From mathcomp Require Import boot order algebra finmap.
#[warning="-warn-library-file-internal-analysis"]
From mathcomp Require Import unstable.
From mathcomp Require Import boolp classical_sets functions contra cardinality.
From mathcomp Require Import filter reals ereal topology normedtype numfun.
From mathcomp Require Import bz_mathcomp_extra.

(**md**************************************************************************)
(* # Extensions for MathComp-Analysis                                         *)
(*                                                                            *)
(* `cplt_hull P`                                                              *)
(* : the relative complement of A in convex hull of A                         *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma is_subset1P (T : Type) (A : set T) : is_subset1 A ->
  A = set0 \/ exists a, A = [set a].
Proof.
move=> A1.
have [|/set0P[x Ax]] := eqVneq A set0; first by left.
right; exists x.
apply/seteqP; split => [y|y ->//].
by move/A1; exact.
Qed.

Lemma is_subset1_set1 {R : realType} (A : set R) : A !=set0 -> is_subset1 A ->
  A = [set xget point A].
Proof.
move=> A0 A1.
case: xgetP => /= [_ -> Aget|].
  apply/seteqP; split => [x Ax/=|x/= ->//].
  exact: A1.
by case: A0 => s As /(_ s).
Qed.

(* TODO: not used *)
Definition is_subset2 {T : eqType} (A : set T) :=
  exists r s : T, r != s /\ A = [set r; s].

Section inf_sup_lemmas.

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

End inf_sup_lemmas.

Lemma image_bigcup_disjoint T U (f : T -> U) I (D : set I)
    (F : I -> set T) :
  trivIset D F -> f @` (\bigcup_(i in D) F i) = \bigcup_(i in D) f @` F i.
Proof.
move=> DS.
apply/seteqP; split => [_ [x [i Di Six <-]]|_ [i Di [x Six <-]]].
  by exists i.
by exists x => //; exists i.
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

Section Rbounded_closed_compact.
Context {R : realType}.

(* can be proved by bounded_closed_compact? *)
Lemma Rbounded_closed_compact (A : set R) :
  bounded_set A -> closed A -> compact A.
Proof.
move=> [M [Mreal normAltM]] Acl.
have Mnco : compact `[(- (M + 1)), (M + 1)] by exact: segment_compact.
apply: subclosed_compact Acl Mnco _ => v /normAltM normvleM.
suff : `|v| <= M + 1 by rewrite ler_norml.
by apply: le_trans (normvleM _ _); last by rewrite ltrDl.
Qed.

End Rbounded_closed_compact.

(* TODO: generalize and PR *)
Section bounded_set_lemmas.
(*
Context {K : realType}.
Context {V : normedModType K}.
 *)
Context {R : realType}.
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
exists (maxr `|u| `|l|); split => //.
  by rewrite num_real.
move=> x ulx z Az/=.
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

Lemma Rcompact_boundE :
  @compact R = [set A | [/\ closed A, has_ubound A & has_lbound A]].
Proof.
rewrite eqEsubset.
split.
- move=> A; split.
  + exact: compact_closed.
  + apply: bounded_has_ubound; exact: compact_bounded.
  + apply: bounded_has_lbound; exact: compact_bounded.
- move=> A [cA haslbA hasubA].
  apply: Rbounded_closed_compact => //.
  by rewrite Rbounded_setE.
Qed.

End bounded_set_lemmas.

Section mv_to_constructive_ereal.
Context {R : realDomainType}.
Implicit Types (x y z u a b : \bar R) (r : R).

(* NB: to appear in MCA 1.19.0 (PR 2134) *)
Lemma bigmaxe_fin_num def (s : seq (\bar R)) : s != [::] ->
  {in s, forall x, (def <= x)%E /\ x \is a fin_num} ->
  \big[maxe/def]_(i <- s) i \is a fin_num.
Proof.
elim: s => // h [_ _ /(_ h)|h' t ih _ /forall_cons[[defh hfin] h'tfin]].
  rewrite mem_seq1 => /(_ (eqxx _))[/max_idPl defh hfin].
  by rewrite big_seq1_id defh.
by rewrite big_cons -fine_max// ih.
Qed.

End mv_to_constructive_ereal.

Lemma ereal_le_bigmax_seq2 {R : realType} {T : eqType} (r s : seq T) (F F' : T -> \bar R) :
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

(* TODO: to appear in MCA 1.19.0 *)
Lemma itv_partition_nth_ge_with_def {d} {T : porderType d} (def a b : T) s m :
  (m < (size s).+1)%N ->
  itv_partition a b s -> (a <= nth def (a :: s) m)%O.
Proof.
elim: m s a b def => [s a b ? _//|n ih [//|h t] a b def].
rewrite ltnS => nh [/= /andP[ah ht] lb].
rewrite (le_trans (ltW ah))//.
exact: (ih _ _ b).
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

Lemma proper_itvoo_cc {R : realType} (a b c d : R) : a < b ->
  (c <= a) /\ (b <= d) -> [set` `]a, b[ ] `<` [set` `[c, d] ].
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

Lemma proper_itvoo {R : realType} (a b c d : R) : a < b ->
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

Lemma perm_eq_trivIset_ord {T : eqType} {n} (s1 s2 : n.-tuple (set T)) (D : set nat) :
  `I_n `<=` D -> perm_eq s1 s2 -> trivIset D (nth set0 s1) -> trivIset D (nth set0 s2).
Proof.
move=> InD s12.
apply: perm_eq_trivIset => //.
by rewrite size_tuple.
Qed.

Section continuous_interval.
Context {R : realType}.
Variables (D : set R) (f : R -> R).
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

(* complement hull? *)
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

(* NB: PR in progress *)
Lemma not_nonemptyP A : ~ (A !=set0) <-> A = set0.
Proof. by split; [|move=> ->]; move/set0P/negP; [move/negbNE/eqP|]. Qed.

Lemma has_ubound_cplt_hull A :
  has_ubound A -> has_ubound (cplt_hull A).
Proof.
move=> /[dup]/asboolP u [ub ubAub]; exists ub => x [+ _].
have [|/=/contrapT A0] := pselect (~ (A !=set0)).
  by move/not_nonemptyP ->; rewrite RhullK ?inE.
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

(* unused *)
Lemma cplt_hull_sup A : has_ubound A -> ~ (cplt_hull A) (sup A).
Proof.
move=> ubA; rewrite /cplt_hull/= in_itv/= andC -implypN => Asup.
by move/asboolPn: (Asup); move/asboolP: (ubA) => -> -> /=; rewrite ltxx andbF.
Qed.

(* notable property of cplt_hull *)
(*
Lemma rray_has_ubound_cplt_hull A :
  A \in (nbhs +oo) -> has_ubound (cplt_hull A).
Proof.
rewrite inE.
move=> [b [_ Hb]].
Abort.
*)

Lemma cplt_hull_lt_sup A :
  has_ubound A -> cplt_hull A `<=` [set x | x < sup A].
Proof.
move=> hasubA x [/= + nAx].
rewrite in_itv/=; move/andP => [_]; rewrite ifT; first by exact/asboolP.
have [/asboolP/= ?|//] := boolP `[< A (sup A)>];
by rewrite le_eqVlt => /predU1P[|//] => ?; subst.
Qed.

(* unused *)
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

Lemma finite_seqP_new {T : eqType} A :
   finite_set A <-> exists2 s : seq T, uniq s & A = [set` s]%fset.
Proof.
elim/eqPchoice: T => T in A *; rewrite finite_fsetP.
split=> [[X ->]|[s us ->]]; first by exists X.
by exists [fset x | x in s]%fset; apply/seteqP; split=> x /=; rewrite inE.
Qed.

(* TODO: PR ここから *)

Section closure_neitv_ereal.
Context {R : realFieldType}.
Implicit Types a b : \bar R.
Local Open Scope ereal_scope.

(* PR #1848 *)
Lemma closure_eneitv_oo a b : a < b ->
  closure `]a, b[%classic = `[a, b]%classic.
Proof.
Abort.

End closure_neitv_ereal.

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

(* PR#1848 *)
Lemma closure_neitv_oc a b : a < b ->
  closure `]a, b]%classic = `[a, b]%classic.
Proof.
move=> ab.
rewrite eqEsubset; split.
  rewrite (closure_id `[a, b]%classic).1.
    rewrite -closure_itvoo//.
    exact: closed_closure.
  exact/closureS/subset_itv_oc_cc.
rewrite -closure_itvoo//.
exact/closureS/subset_itv_oo_oc.
Qed.

(* PR#1848 *)
Lemma closure_neitv_co a b : a < b ->
  closure `[a, b[%classic = `[a, b]%classic.
Proof.
move=> ab.
rewrite eqEsubset; split.
  rewrite (closure_id `[a, b]%classic).1.
    rewrite -closure_itvoo//.
    exact: closed_closure.
  by apply: closureS; exact: subset_itv_co_cc.
rewrite -closure_itvoo//.
by apply: closureS; exact: subset_itv_oo_co.
Qed.

(* PR#1848 *)
Lemma closure_neitv_cc a b : a < b ->
  closure `[a, b]%classic = `[a, b]%classic.
Proof.
symmetry; apply/closure_id; rewrite -closure_itvoo//.
exact: closed_closure.
Qed.

(* PR#1848 *)
Lemma closure_neitv_bnd a b (x y : bool) : a < b ->
  closure [set` (Interval (BSide x a) (BSide y b))] = `[a, b]%classic.
Proof.
move=> ab.
case: x; case: y.
- exact: closure_neitv_co.
- exact: closure_neitv_cc.
- exact: closure_itvoo.
- exact: closure_neitv_oc.
Qed.

(* PR#1848 *)
Lemma closure_neitv_rray (a : R) :
  closure `]a, +oo[%classic = `[a, +oo[%classic.
Proof.
set x := a + 1.
have -> : (`]a, +oo[ = `]a, x[ `|` `[x, +oo[)%classic.
  by apply: itv_bndbnd_setU => //; rewrite bnd_simp ltrDl.
rewrite closureU -((closure_id _).1 (@rray_closed _ _ _)).
rewrite closure_itvoo; first by rewrite ltrDl.
rewrite -(setUitv1 true) ?bnd_simp; first by rewrite lerDl.
rewrite -setUA [[set x] `|` _]setUidr.
  by rewrite -set_itv1; apply: subset_itvl.
apply/esym.
by apply: itv_bndbnd_setU => //; rewrite bnd_simp lerDl.
Qed.

(* PR#1848 *)
Lemma closure_neitv_lray (a : R) :
  closure `]-oo, a[%classic = `]-oo, a]%classic.
Proof.
set x := a - 1.
have -> : (`]-oo, a[ = `]-oo, x] `|` `]x, a[)%classic.
  by apply: itv_bndbnd_setU => //; rewrite bnd_simp gtrBl.
rewrite closureU -((closure_id _).1 (@lray_closed _ _ _)).
rewrite closure_itvoo; first by rewrite gtrBl.
rewrite -(setU1itv false) ?bnd_simp//; first by rewrite gerBl.
rewrite setUA [_ `|` [set x]]setUidl.
  by rewrite -set_itv1; apply: subset_itvr.
apply/esym.
by apply: itv_bndbnd_setU => //; rewrite bnd_simp gerBl.
Qed.

(*
Lemma closure_neitv (i : interval R) :
  closure [set` i] = (* ? *)
*)

End closure_neitv_real.

Lemma closureN {R : realType} (A : set R) r : closure (-%R @` A) (- r) <-> closure A r.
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

Module closure_bigcup.
Section closure_bigcup.
Context {R : realType}.

(* StackExchange :
  https://math.stackexchange.com/questions/195311/
  union-of-closure-of-sets-is-the-closure-of-the-union-true-for-finite-false-for
 *)
Lemma in_mem_closedP (x : R) (A : set R) :
  closure A x <->
 (forall U, nbhs x U -> U `&` A !=set0).
Proof.
split.
  rewrite closureEnbhs/= => H U xU.
  rewrite setIC.
  exact: H.
move=> H.
rewrite closureEnbhs/= => C D AC xD.
have := H _ xD.
rewrite setIC.
exact: subsetI_neq0.
Qed.

End closure_bigcup.
End closure_bigcup.
