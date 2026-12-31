From HB Require Import structures.
From mathcomp Require Import boot order interval_inference ssralg ssrnum.
From mathcomp Require Import ssrint interval archimedean.
From mathcomp Require Import boolp contra classical_sets functions.
From mathcomp Require Import reals ereal topology normedtype.
From mathcomp Require Import sequences measure lebesgue_measure numfun realfun.
From mathcomp Require Import measurable_realfun.
From mathcomp Require Import bz_analysis_extra lebesgue_measure_extra
  oscillation contiguous.

(**md**************************************************************************)
(* # Banach–Zarecki Theorem (lemma 4)                                         *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ene4.
Context {R : realType} (a b : R).
Hypothesis ab : a <= b.
Local Notation mu := (@lebesgue_measure R).
Local Open Scope ereal_scope.

Lemma ene4 (f : R -> R) (P : set R) :
  is_interval (f @` `[a, b]) ->
  closed P ->
  Rhull P = `[a, b] ->
  let a_ := contiguous_itvs1 P in
  let b_ := contiguous_itvs2 P in
  `|f b - f a|%:E <= mu (f @` `[a, b])
   <= mu (f @` P) + \sum_(0 <= i <oo) oscillation f `[a_ i, b_ i]%classic.
Proof.
move=> fab closedP.
move=> /[dup]/eq_Rhull_itvccP[[haslbP Pinf infa] [hasubP Psup supa]] Pab.
rewrite /=.
set a_ := contiguous_itvs1 P.
set b_ := contiguous_itvs2 P.
have compactP : compact P.
  apply: Rbounded_closed_compact => //.
  by rewrite Rbounded_setE.
have step1 : f @` `[a, b] = (f @` P) `|` \bigcup_i f @` `](a_ i), (b_ i)[.
  rewrite -image_bigcup_disjoint; first exact: trivIset_contiguous_itvs12.
  rewrite -image_setU; congr (f @` _).
  apply/seteqP; split.
    rewrite /a_ -cplt_hull_bigcup_contiguous_itvs//.
    rewrite setDUK; first exact: sub_Rhull.
    by rewrite Pab.
  rewrite -Pab.
  rewrite subUset; split; first exact: sub_Rhull.
  apply: bigcup_sub => i _.
  have -> : `]a_ i, b_ i[%classic = [set` Rhull (contiguous_itvs P i)].
    rewrite /Rhull.
    rewrite ifT; first exact/asboolP/has_lbound_contiguous_itvs.
    rewrite ifT; first exact/asboolP/has_ubound_contiguous_itvs.
    congr ([set` Interval (BSide _ _) (BSide _ _)]); apply: eq_fun => _.
    - apply/esym/asboolF.
      apply: open_haslb_memNinf.
      + exact: has_lbound_contiguous_itvs.
      + exact: open_contiguous_itvs.
    - apply/esym/asboolP.
      apply: open_hasub_memNsup.
      + exact: has_ubound_contiguous_itvs.
      + exact: open_contiguous_itvs.
  rewrite RhullK.
    by rewrite inE; exact: is_interval_contiguous_itvs.
  apply: (subset_trans (@contiguous_itvsS _ P i)).
  exact: cplt_hull_subset_Rhull.
apply/andP; split; first exact: is_itv_dist_le_measure.
rewrite step1.
apply: (@le_trans _ _ (mu (f @` P) + mu (\bigcup_i (f @` `]a_ i, b_ i[)))).
  exact: outer_measureU2.
apply: leeD2l.
apply: le_trans.
  exact: outer_measure_sigma_subadditive.
rewrite /=.
apply: lee_nneseries; first by move=> i _ _; exact: outer_measure_ge0.
move=> n _; apply: measure_image_le_oscillation.
exact: contiguous_itvs1_le_contiguous_itvs2.
Qed.

End ene4.

Section ene4_cover.
Context {R : realType} (a b : R).
Hypothesis ab : a <= b.
Local Notation mu := (@lebesgue_measure R).

Local Open Scope ereal_scope.

Lemma ene4_cover (f : R -> R) (P : set R) (A B : R^nat) :
  is_interval (f @` `[a, b]) ->
  [set` Rhull P] `<=` `[a, b]%classic ->
  `[a, b]%classic `<=` P `|` \bigcup_(i in [set i | `[A i, B i] `<=` `[a, b]])
                      `]A i, B i[%classic ->
  `|f b - f a|%:E <= mu (f @` `[a, b])
  <= mu (f @` P) +
  \sum_(0 <= i <oo | `[< `[A i, B i] `<=` `[a, b] >]) oscillation f `[A i, B i].
Proof.
move=> fab Pab abSubPxy.
have ubP : has_ubound P.
  by exists b => ?; move/(@sub_Rhull _)/Pab => /= /itvP ->.
have lbP : has_lbound P.
  by exists a => ?; move/(@sub_Rhull _)/Pab => /= /itvP ->.
have H1 : f @` `[a, b] `<=` (f @` P) `|`
    \bigcup_(i in [set i | `[A i, B i] `<=` `[a, b]]) f @` `[A i, B i].
  rewrite -image_bigcup -image_setU.
  apply: image_subset.
  apply: (subset_trans abSubPxy).
  apply: setUS.
  apply: subset_bigcup => i _.
  exact: subset_itv_oo_cc.
apply/andP; split; first exact: is_itv_dist_le_measure.
apply: (le_trans (le_outer_measure mu _ _ H1)).
apply: (le_trans (outer_measureU2 _ _ _)).
rewrite leeD2l//.
rewrite bigcup_mkcond.
apply: (le_trans (outer_measure_sigma_subadditive _ _)).
rewrite [leLHS](_: _ =  \sum_(0 <= i <oo)
       (if i \in (fun j : nat => `[< `[A j, B j] `<=` `[a, b] >])
        then mu (f @` `[A i, B i])
        else 0)).
  by apply: eq_eseriesr => n _; case: ifP.
rewrite -eseries_mkcond; apply: lee_nneseries => // n.
rewrite inE => xyab.
exact: measure_le_oscillation.
Qed.

End ene4_cover.
