From HB Require Import structures.
From mathcomp Require Import boot order interval_inference ssralg ssrnum.
From mathcomp Require Import ssrint interval archimedean perm finmap.
#[warning="-warn-library-file-internal-analysis"]
From mathcomp Require Import unstable.
From mathcomp Require Import boolp classical_sets functions contra cardinality.
From mathcomp Require Import reals topology normedtype ereal sequences derive.
From mathcomp Require Import measure lebesgue_measure numfun realfun.
From mathcomp Require Import measurable_realfun.
From mathcomp Require Import bz_mathcomp_extra bz_analysis_extra.
From mathcomp Require Import interval_seq.

(**md**************************************************************************)
(* # Contiguous intervals                                                     *)
(*                                                                            *)
(* `contiguous_itvs A`                                                        *)
(* : the sequence of contiguous intervals if `A` is closed (and `set0` o.w.)  *)
(* : They are the intervals $]a_i,b_i[$ such that                             *)
(* : $\mathrm{hull}(A) \backslash A$ = \bigcup_i ]a_i,b_i[                    *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(* NB: A is supposed to be a perfect set so that A is closed *)
Definition contiguous_itvs {R : realType} (A : set R) : (set R)^nat :=
  match pselect (closed A) with
  | left H => open_disjoint_itv (closed_open_cplt_hull H)
  | right _ => cst set0
  end.

Definition contiguous_itvs1 {R : realType} (A : set R) : R^nat :=
  fun n => inf (contiguous_itvs A n).

Definition contiguous_itvs2 {R : realType} (A : set R) : R^nat :=
  fun n => sup (contiguous_itvs A n).


Section contiguous_intervals_lemmas.
Context {R : realType}.
Implicit Type (A : set R).

Lemma open_contiguous_itvs A n : open (contiguous_itvs A n).
Proof.
rewrite /contiguous_itvs; case: pselect => cA//.
exact: open_disjoint_itv_open.
Qed.

Lemma is_interval_contiguous_itvs A n :
  is_interval (contiguous_itvs A n).
Proof.
rewrite /contiguous_itvs; case: pselect => cA//.
exact: open_disjoint_itv_is_interval.
Qed.

Lemma disjoint_contiguous_itvs A :
  trivIset [set: nat] (contiguous_itvs A).
Proof.
rewrite /contiguous_itvs; case: pselect => cA//.
  exact: open_disjoint_itv_trivIset.
exact: trivIset_set0.
Qed.

Lemma contiguous_itvs_not_nested A m n : contiguous_itvs A m !=set0 ->
  ~ contiguous_itvs A m `<` contiguous_itvs A n.
Proof.
move=> m0.
have [->|mn] := eqVneq m n.
  exact: properxx.
rewrite properEneq.
apply/not_andP.
have /trivIsetP/(_ m n Logic.I Logic.I mn) mn0 := @disjoint_contiguous_itvs A.
right.
move/setIidPl.
rewrite mn0 => /esym/eqP.
exact/negP/set0P.
Qed.

Lemma cplt_hull_contiguous_itvs A : closed A ->
  cplt_hull A = \bigcup_k (contiguous_itvs A) k.
Proof.
move=> cA.
rewrite /contiguous_itvs; case: pselect => ? //.
by rewrite -open_disjoint_itv_bigcup.
Qed.

Lemma contiguous_itvs_Rhull (A : set R) : closed A ->
  \bigcup_k contiguous_itvs A k `|` A = [set` Rhull A].
Proof.
move=> cA.
by rewrite -cplt_hull_contiguous_itvs// /cplt_hull setDKU//; exact: sub_Rhull.
Qed.

Lemma contiguous_itvs_subsetC A n :
  contiguous_itvs A n `<=` ~` A.
Proof.
rewrite /contiguous_itvs; case: pselect => cA//=.
apply: (@subset_trans _ (cplt_hull A)); last first.
  exact: cplt_hull_complement.
rewrite [in X in _ `<=` X](open_disjoint_itv_bigcup (closed_open_cplt_hull cA)).
exact: bigcup_sup.
Qed.

Lemma contiguous_itvsS A n :
  contiguous_itvs A n `<=` cplt_hull A.
Proof.
have [cA|cA] := pselect (closed A).
  by rewrite (cplt_hull_contiguous_itvs cA); exact: bigcup_sup.
(* NB: needs lemma here *)
by rewrite /contiguous_itvs; case: pselect.
Qed.

Lemma has_lbound_contiguous_itvs A :
  has_lbound A -> forall n, has_lbound (contiguous_itvs A n).
Proof.
move/inf_lt_cplt_hull => lbA i; exists (inf A) => r.
by move/contiguous_itvsS/lbA => /= /ltW.
Qed.

Lemma has_ubound_contiguous_itvs A :
  has_ubound A -> forall n, has_ubound (contiguous_itvs A n).
Proof.
move/cplt_hull_lt_sup => lbA i; exists (sup A) => r.
by move/contiguous_itvsS/lbA => /= /ltW.
Qed.

Lemma contiguous_itvs1_le_contiguous_itvs2 A n :
  has_lbound A ->
  has_ubound A ->
  (contiguous_itvs1 A n <= contiguous_itvs2 A n)%R.
Proof.
move=> ? ?.
rewrite /contiguous_itvs1 /contiguous_itvs2.
rewrite has_bound_inf_sup//.
  exact: has_lbound_contiguous_itvs.
exact: has_ubound_contiguous_itvs.
Qed.

Lemma bigcup_contiguous_itvs_fine A :
  compact A -> cplt_hull A =
      \bigcup_k `](contiguous_itvs1 A k),
                  (contiguous_itvs2 A k)[%classic.
Proof.
move=> cA.
have closedA : closed A by exact: compact_closed.
rewrite cplt_hull_contiguous_itvs//.
apply: eq_bigcupr => n _.
transitivity [set` Rhull (contiguous_itvs A n)].
  by rewrite RhullK//; rewrite inE; exact: is_interval_contiguous_itvs.
have haslbA : has_lbound A.
  apply: bounded_has_lbound.
  exact: compact_bounded.
have hasubA : has_ubound A.
  apply: bounded_has_ubound.
  exact: compact_bounded.
have [haslbciA hasubciA citvAinf citvAsup] :
  [/\ has_lbound (contiguous_itvs A n),
       has_ubound (contiguous_itvs A n),
       ~ contiguous_itvs A n (inf (contiguous_itvs A n))&
       ~ contiguous_itvs A n (sup (contiguous_itvs A n))].
  split.
  - exact: has_lbound_contiguous_itvs.
  - exact: has_ubound_contiguous_itvs.
  - apply: open_haslb_memNinf.
    + exact: has_lbound_contiguous_itvs.
    + exact: open_contiguous_itvs.
  - apply: open_hasub_memNsup.
    + exact: has_ubound_contiguous_itvs.
    + exact: open_contiguous_itvs.
rewrite /contiguous_itvs1/contiguous_itvs2/Rhull/=.
move/asboolP: haslbciA ->; move/asboolP: hasubciA ->.
by move/asboolF: citvAinf ->;move/asboolF: citvAsup ->.
Qed.

Lemma fine_contiguous_itvs1 A : (*compact A ->*)
  forall i, contiguous_itvs1 A i = inf (contiguous_itvs A i).
Proof. by []. Qed.

Lemma fine_contiguous_itvs2 A : (*compact A ->*)
  forall i, contiguous_itvs2 A i = sup (contiguous_itvs A i).
Proof. by []. Qed.

(* unused *)
Lemma contiguous_ooitv A :
  has_ubound A -> has_lbound A ->
  forall i, (contiguous_itvs A i) =
   `]contiguous_itvs1 A i, contiguous_itvs2 A i[%classic.
Proof.
move=> /[dup] hasubA [u Au] /[dup] haslbA [l Al] i.
rewrite /contiguous_itvs1/contiguous_itvs2.

rewrite -{1}(@RhullK _ (contiguous_itvs A i)).
  by rewrite inE; exact: is_interval_contiguous_itvs.

rewrite /Rhull.
rewrite 2?ifT/=.
- exact/asboolP/has_lbound_contiguous_itvs.
- exact/asboolP/has_ubound_contiguous_itvs.
have : ~ contiguous_itvs A i(inf (contiguous_itvs A i)).
   apply: open_haslb_memNinf.
    exact: has_lbound_contiguous_itvs.
  exact: open_contiguous_itvs.
have : ~ contiguous_itvs A i (sup (contiguous_itvs A i)).
  apply: open_hasub_memNsup.
    exact: has_ubound_contiguous_itvs.
  exact: open_contiguous_itvs.
by move=> /asboolF -> /asboolF ->//=.
(* lemma? *)
(*rewrite eqEsubset; split.
  by move=> z [x/= + <-]; rewrite 2!in_itv/= 2!lte_fin.
move=> z/=; rewrite in_itv/= => /andP[infz zsup].
have finz : z \is a fin_num.
  rewrite fin_numElt; apply/andP; split.
  - by apply: lt_trans infz; rewrite ltNyr.
  - by apply: (lt_trans zsup); rewrite ltry.
move: infz zsup.
move/EFin_fin_numP : finz => [x ->]; rewrite 2!lte_fin => infx xsup.
by exists x => //; rewrite in_itv/= infx xsup.*)
Qed.

End contiguous_intervals_lemmas.

Section lemmas_for_contiguous_intervals_support.
Context {R : realType}.
Local Notation mu := (@completed_lebesgue_measure R).

Lemma is_subset1_countable (A : set R) : is_subset1 A -> countable A.
Proof.
move=> A1.
have[->|] := eqVneq A set0.
  done.
move/set0P/is_subset1_set1/(_ A1) ->.
exact: countable1.
Qed.

Lemma is_subset1_isolated (r : R) : isolated [set r] = [set r].
Proof.
apply/seteqP; split; first exact: isolatedS.
move=> _/= ->; split => /=.
  by rewrite inE.
exists (ball r 1) => //.
  exact: nbhsx_ballx.
rewrite setIidr// => _ ->.
exact: ballxx.
Qed.

Lemma perfect_set1 (r : R) : ~ perfect_set [set r].
Proof.
move/perfectP => -[_].
rewrite is_subset1_isolated.
move=> /eqP; apply/negP/set0P.
by exists r.
Qed.

(* TODO: PR *)
Lemma closure_inf (A : set R) : A !=set0 -> has_lbound A -> closure A (inf A).
Proof.
move=> /nonemptyN A0 /has_lb_ubN lbndA.
have /closureN := closure_sup A0 lbndA.
by rewrite -/(inf A) setNK.
Qed.

Lemma compact_Rhull (Z : set R) : compact Z -> Z !=set0 -> Rhull Z = `[inf Z, sup Z].
Proof.
rewrite Rcompact_boundE/= => -[closedZ ubndZ lbndZ] Z0.
rewrite /Rhull !(introT (@asboolP _) _)//.
- rewrite {1}((closure_id _).1 closedZ).
  by apply: closure_inf.
- rewrite {1}((closure_id _).1 closedZ).
  exact: closure_sup.
Qed.

Lemma lebesgue_measure_gt0 (P : set R) :
  compact P -> is_interval P -> P !=set0 -> ~ is_subset1 P ->
  (0 < lebesgue_measure P)%E.
Proof.
rewrite Rcompact_boundE => /= -[closedP ubndP lbndP].
move/is_intervalP => PE P0 P1.
rewrite PE compact_Rhull//; first by rewrite Rcompact_boundE.
rewrite lebesgue_measure_itv/= lte_fin -EFinD.
rewrite has_bound_not_subset1_inf_sup//.
by rewrite lte_fin subr_gt0 has_bound_not_subset1_inf_sup.
Qed.

Lemma sort_sorted_fst_iota (p : seq (R * R)) n :
  let le1 := (fun x y : R * R => x.1 <= y.1) in
  sorted le1 p ->
  size p = n ->
  sorted <=%R [seq (p`_i).1 | i <- iota 0 n].
Proof.
move=> le1 le1p pn.
rewrite (map_comp fst).
rewrite sorted_map.
rewrite -/lt1 -pn.
by rewrite map_nth_iota ?subn0// drop0 take_size.
Qed.

Lemma setD_bigcup_itvoo (c d : R) (a_ b_ : R^nat) n :
  (forall i, (i < n.+1)%N -> a_ i \in `[c, d]) ->
  (forall i, (i < n.+1)%N -> b_ i \in `[c, d]) ->
  sorted <=%R [seq a_ i | i <- iota 0 n.+1] ->
  sorted <=%R [seq b_ i | i <- iota 0 n.+1] ->
  (forall i, (i < n)%N -> b_ i <= a_ i.+1) ->
  `[c, d] `\` \big[setU/set0]_(i < n.+1) `]a_ i, b_ i[%classic =
  `[c, a_ 0]  `|`
  \big[setU/set0]_(i < n) `[b_ i, a_ i.+1]%classic `|`
  `[b_ n, d].
Proof.
elim: n c d a_ b_ => [c d a_ b_ acd bcd sorteda sortedb blea|].
  rewrite big_ord0 setU0 big_ord_recl/= big_ord0 setU0.
  rewrite setDE setCitv/= setIUr; congr setU.
  - rewrite -itv_setI/=.
    rewrite /Order.meet/=.
    rewrite meet_r ?bnd_simp//.
    by rewrite (itvP (acd 0 _)).
  - rewrite -itv_setI/=.
    rewrite /Order.meet/=.
    rewrite meet_l//.
    rewrite join_r ?bnd_simp//.
    by rewrite (itvP (bcd 0 _)).
move=> n ih c d a_ b_ acd bcd sorteda sortedb blea.
rewrite big_ord_recr/=.
rewrite setDE.
rewrite setCU.
rewrite setIA.
rewrite setIAC.
rewrite (_ : `[c, d] `&` _ = `[c, a_ n.+1] `|` `[b_ n.+1, d]).
  rewrite setCitv//= setIUr.
  rewrite -!itv_setI/=.
  rewrite /Order.meet/=.
  rewrite meet_r ?bnd_simp//.
    by rewrite (itvP (acd _ _)).
  rewrite join_l//.
  rewrite meet_l ?bnd_simp//.
  rewrite join_r// bnd_simp.
  by rewrite (itvP (bcd _ _)).
rewrite setIUl.
rewrite -setDE.
rewrite ih//.
- move=> i ni.
  rewrite in_itv/=.
  rewrite (itvP (acd _ _))/=; first by rewrite (ltn_trans ni).
  have := sorted_leq_nth le_trans lexx 0 sorteda i n.+1.
  rewrite !inE !size_map size_iota.
  move=> /(_ (ltnW ni) ltac:(by []) (ltnW ni)).
  rewrite (nth_map 0) ?size_iota; first exact: ltnW.
  rewrite nth_iota//; first exact: ltnW.
  by rewrite (nth_map 0) ?size_iota// nth_iota//.
- move=> i ni.
  rewrite in_itv/=.
  rewrite (itvP (bcd _ _))/=; first by rewrite ltnS ltnW.
  rewrite (le_trans (blea i _))//.
  have [->//|] := eqVneq i n.
  rewrite eq_le negb_and -!ltNge => /orP[|].
    rewrite ltEnat/= => ltni.
    have := leq_trans ni ltni.
    by rewrite ltnn.
  rewrite ltEnat/= => ltni.
  have := sorted_leq_nth le_trans lexx 0 sorteda i.+1 n.+1.
  rewrite !inE !size_map size_iota.
  move=> /(_ (ltnSE ni) ltac:(by []) ni).
  rewrite (nth_map 0) ?size_iota; first exact: ltnW.
  rewrite nth_iota//.
  by rewrite (nth_map 0) ?size_iota// nth_iota//.
- apply: subseq_sorted sorteda.
    exact: le_trans.
  apply: map_subseq.
  rewrite -(addn1 n.+1).
  rewrite iotaD.
  exact: prefix_subseq.
- apply: subseq_sorted sortedb.
    exact: le_trans.
  apply: map_subseq.
  rewrite -(addn1 n.+1).
  rewrite iotaD.
  exact: prefix_subseq.
- move=> k kn.
  apply: blea.
  by rewrite ltnS ltnW.
rewrite [in RHS]big_ord_recr/=.
rewrite -!setUA.
congr setU.
congr setU.
congr setU.
rewrite setIidl//.
apply: subsetCr.
rewrite -[X in X `<=` _](bigcup_mkord _ (fun i => `]a_ i, b_ i[%classic)).
move=> r [i ni/= rab].
rewrite in_itv/=.
apply/negP; rewrite negb_and; apply/orP; left.
rewrite -ltNge.
rewrite (@lt_le_trans _ _ (b_ i))//.
  by rewrite (itvP rab).
have := sorted_leq_nth le_trans lexx 0 sortedb i n.+1.
rewrite !inE !size_map size_iota.
move=> /(_ (ltnW ni) ltac:(by []) (ltnW ni)).
rewrite !(nth_map 0) ?size_iota//; first exact: ltnW.
by rewrite !nth_iota//; last exact: ltnW.
Qed.

(* TODO: move *)
Lemma set1_not_open (x : R) : ~ open [set x].
Proof. by rewrite openE/= interior_set1 => /(_ x); exact. Qed.

Lemma contiguous_itvs1_lt_contiguous_itvs2 (A : set R) n :
  has_lbound A ->
  has_ubound A ->
  contiguous_itvs A n !=set0 ->
  (contiguous_itvs1 A n < contiguous_itvs2 A n)%R.
Proof.
move=> ? ? A0.
rewrite /contiguous_itvs1 /contiguous_itvs2.
apply: has_bound_not_subset1_inf_sup.
- exact: has_lbound_contiguous_itvs.
- exact: has_ubound_contiguous_itvs.
- move/is_subset1_set1 => /(_ A0)A1.
  have := @open_contiguous_itvs _ A n.
  by rewrite A1; exact: set1_not_open.
Qed.

Lemma contiguous_itvs2_notin' (Z : set R) j l : compact Z ->
  contiguous_itvs Z j !=set0 ->
  j != l ->
  (contiguous_itvs2 Z j)
    \notin `]contiguous_itvs1 Z l, contiguous_itvs2 Z l[.
Proof.
move=> /[dup] cZ; rewrite Rcompact_boundE/= => -[closeZ uZ lZ] Zj0 j_neq_l.
rewrite in_itv/=.
rewrite negb_and -[X in _ || X]leNgt -implybE; apply/implyP.
rewrite fine_contiguous_itvs2// fine_contiguous_itvs1// => lj.
rewrite !fine_contiguous_itvs2//.
rewrite leNgt; apply/negP => jl.
have H : contiguous_itvs Z j `&` contiguous_itvs Z l = set0.
  have /trivIsetP := @disjoint_contiguous_itvs _ Z.
  exact.
move: (H).
apply/eqP/set0P.
have ? : inf (contiguous_itvs Z j) < sup (contiguous_itvs Z j).
  exact: contiguous_itvs1_lt_contiguous_itvs2.
have H1 : inf (contiguous_itvs Z j) < inf (contiguous_itvs Z l).
  rewrite ltNge; apply/negP => lj'.
  move: H.
  apply/eqP/set0P.
  pose m := (inf (contiguous_itvs Z j) + sup (contiguous_itvs Z j)) / 2.
  exists m; split.
    rewrite contiguous_ooitv//= in_itv/=.
    rewrite fine_contiguous_itvs1//.
    rewrite fine_contiguous_itvs2//.
    by rewrite !midf_lt//=.
  rewrite contiguous_ooitv//= in_itv/=.
  rewrite fine_contiguous_itvs1//.
  rewrite fine_contiguous_itvs2//.
  apply/andP; split.
    rewrite /m.
    by rewrite (le_lt_trans lj')// midf_lt.
  rewrite (le_lt_trans _ jl)// midf_le//.
  exact/ltW.
pose m : R := (inf (contiguous_itvs Z l) + sup (contiguous_itvs Z j)) / 2.
exists m; split.
  rewrite contiguous_ooitv//= in_itv/=.
  rewrite fine_contiguous_itvs1//.
  rewrite fine_contiguous_itvs2//.
  rewrite !midf_lt// andbT.
  rewrite /m.
  rewrite (lt_le_trans H1)//.
  by rewrite midf_le// ltW.
rewrite contiguous_ooitv//= in_itv/=.
rewrite fine_contiguous_itvs1//.
rewrite  fine_contiguous_itvs2//.
rewrite !midf_lt//=.
rewrite (le_lt_trans _ jl)// midf_le//.
exact: ltW.
Qed.

Lemma contiguous_itvs2_notin (Z : set R) : has_ubound Z -> forall j,
  (contiguous_itvs2 Z j)
    \notin `]contiguous_itvs1 Z j, contiguous_itvs2 Z j[.
Proof.
move=> ubZ j.
rewrite in_itv/=.
by rewrite ltxx andbF.
Qed.

Lemma mem_contiguous_itvs2 (Z : set R) j :
  compact Z ->
  Z !=set0 ->
  contiguous_itvs Z j !=set0 ->
  Z (contiguous_itvs2 Z j).
Proof.
move=> cZ Z0 Zj0.
move: (cZ); rewrite Rcompact_boundE/= => -[closedZ ubndZ lbndZ].
have cpltZE := cplt_hull_contiguous_itvs closedZ.
have H1 : (cplt_hull Z) =
    \bigcup_k `]contiguous_itvs1 Z k, contiguous_itvs2 Z k[%classic.
  rewrite [in LHS]cpltZE; apply: eq_bigcup => // i _.
  by rewrite contiguous_ooitv.
have : (~` (cplt_hull Z)) (sup (contiguous_itvs Z j)).
  move=> H2.
  have : (cplt_hull Z) (sup (contiguous_itvs Z j)).
    by [].
  rewrite H1 => -[l _].
  apply/negP.
  rewrite -fine_contiguous_itvs2//.
  have [->{l}|ij] := eqVneq l j.
    by rewrite in_itv/= ltxx andbF.
  apply: contiguous_itvs2_notin' => //.
  by rewrite eq_sym.
rewrite fine_contiguous_itvs2//.
rewrite /cplt_hull setCD => -[/=|//].
have : sup (contiguous_itvs Z j) \in [set` Rhull Z].
  have H3 : (closure (contiguous_itvs Z j)) (sup (contiguous_itvs Z j)).
    apply: closure_sup => //.
    exact: has_ubound_contiguous_itvs.
  have H4 : closure (contiguous_itvs Z j) `<=` [set` Rhull Z].
    rewrite [X in _ `<=` X](closure_id _).1//.
      rewrite compact_Rhull//.
      exact: itv_closed_ends_closed.
    apply: (@subset_trans _ (closure (cplt_hull Z))).
      rewrite cpltZE.
      apply: closureS.
      by apply: bigcup_sup.
    apply: closureS.
    by apply: cplt_hull_subset_Rhull.
  have := H4 _ H3.
  by rewrite /= inE.
by rewrite inE  =>  ->.
Qed.

Lemma contiguous_itvs1_notin' (Z : set R) j l : compact Z ->
  contiguous_itvs Z j !=set0 ->
  j != l ->
  (contiguous_itvs1 Z j)
    \notin `]contiguous_itvs1 Z l, contiguous_itvs2 Z l[.
Proof.
move=> /[dup] cZ; rewrite Rcompact_boundE/= => -[closeZ uZ lZ] Zj0 j_neq_l.
rewrite in_itv//=.
rewrite negb_and -[X in _ || X]leNgt -implybE; apply/implyP.
rewrite fine_contiguous_itvs1// fine_contiguous_itvs1// => lj.
rewrite leNgt; apply/negP => jl.
have H : contiguous_itvs Z j `&` contiguous_itvs Z l = set0.
  have /trivIsetP := @disjoint_contiguous_itvs _ Z.
  exact.
move: (H).
apply/eqP/set0P.
have ? : inf (contiguous_itvs Z j) < sup (contiguous_itvs Z j).
  exact: contiguous_itvs1_lt_contiguous_itvs2.
have H1 : sup (contiguous_itvs Z l) < sup (contiguous_itvs Z j).
  rewrite ltNge; apply/negP => lj'.
  move: H.
  apply/eqP/set0P.
  pose m := (inf (contiguous_itvs Z j) + sup (contiguous_itvs Z j)) / 2.
  exists m; split.
    rewrite contiguous_ooitv//= in_itv/=.
    rewrite fine_contiguous_itvs1//.
    rewrite fine_contiguous_itvs2//.
    by rewrite !midf_lt//=.
  rewrite contiguous_ooitv//= in_itv/=.
  rewrite fine_contiguous_itvs1//.
  rewrite fine_contiguous_itvs2//.
  apply/andP; split.
    rewrite /m.
    rewrite (lt_le_trans lj)// midf_le//.
    exact/ltW.
  rewrite /m.
  by rewrite (lt_le_trans _ lj')// midf_lt//.
pose m : R := (inf (contiguous_itvs Z j) + sup (contiguous_itvs Z l)) / 2.
exists m; split.
  rewrite contiguous_ooitv//= in_itv/=.
  rewrite fine_contiguous_itvs1//.
  rewrite fine_contiguous_itvs2//.
  rewrite !midf_lt//=.
  rewrite /m.
  rewrite (le_lt_trans _ H1)//.
  by rewrite midf_le// ltW.
rewrite contiguous_ooitv//= in_itv/=.
rewrite fine_contiguous_itvs1//.
rewrite fine_contiguous_itvs2//.
rewrite !midf_lt//= andbT.
rewrite /m.
rewrite (lt_le_trans lj)// midf_le//.
exact: ltW.
Qed.

Lemma mem_contiguous_itvs1 (Z : set R) j :
  compact Z ->
  Z !=set0 ->
  contiguous_itvs Z j !=set0 ->
  Z (contiguous_itvs1 Z j).
Proof.
move=> cZ Z0 Zj0.
move: (cZ); rewrite Rcompact_boundE/= => -[closedZ ubndZ lbndZ].
have cpltZE := cplt_hull_contiguous_itvs closedZ.
have H1 : (cplt_hull Z) =
    \bigcup_k `]contiguous_itvs1 Z k, contiguous_itvs2 Z k[%classic.
  rewrite [in LHS]cpltZE; apply: eq_bigcup => // i _.
  by rewrite contiguous_ooitv.
have : (~` (cplt_hull Z)) (inf (contiguous_itvs Z j)).
  move=> H2.
  have : (cplt_hull Z) (inf (contiguous_itvs Z j)).
    by [].
  rewrite H1 => -[l _].
  apply/negP.
  rewrite -fine_contiguous_itvs1//.
  have [->{l}|ij] := eqVneq l j.
    by rewrite in_itv/= ltxx/=.
  apply: contiguous_itvs1_notin' => //.
  by rewrite eq_sym.
rewrite fine_contiguous_itvs1//.
rewrite /cplt_hull setCD => -[/=|//].
have : inf (contiguous_itvs Z j) \in [set` Rhull Z].
  have H3 : (closure (contiguous_itvs Z j)) (inf (contiguous_itvs Z j)).
    apply: closure_inf => //.
    exact: has_lbound_contiguous_itvs.
  have H4 : closure (contiguous_itvs Z j) `<=` [set` Rhull Z].
    rewrite [X in _ `<=` X](closure_id _).1//.
      rewrite compact_Rhull//.
      exact: itv_closed_ends_closed.
    apply: (@subset_trans _ (closure (cplt_hull Z))).
      rewrite cpltZE.
      apply: closureS.
      by apply: bigcup_sup.
    apply: closureS.
    by apply: cplt_hull_subset_Rhull.
  have := H4 _ H3.
  by rewrite /= inE.
by rewrite inE  =>  ->.
Qed.

End lemmas_for_contiguous_intervals_support.

Section contiguous_intervals_support.
Context {R : realType}.

Definition contiguous_itvs_support (U : set R) : set nat :=
  [set i | contiguous_itvs U i !=set0].

Lemma bigcup_contiguous_itvs_support (P : set R) :
  \bigcup_k contiguous_itvs P k =
  \bigcup_(k in contiguous_itvs_support P) contiguous_itvs P k.
Proof.
rewrite [RHS]bigcup_mkcond.
apply: eq_bigcupr => i _.
case: ifPn => //.
rewrite notin_setE /contiguous_itvs_support/=.
by move/set0P/negP/negPn/eqP.
Qed.

Lemma contiguous_itvs_sort' (P : set R) i j :
  has_lbound P -> has_ubound P ->
  contiguous_itvs P j !=set0 ->
  contiguous_itvs1 P i <= contiguous_itvs1 P j ->
  contiguous_itvs2 P i <= contiguous_itvs2 P j.
Proof.
move=> lbP ubP Pj0 infsupi.
have ? : has_lbound (contiguous_itvs P i).
  exact: has_lbound_contiguous_itvs.
have ? : has_ubound (contiguous_itvs P i).
  exact: has_ubound_contiguous_itvs.
have ? : has_lbound (contiguous_itvs P j).
  exact: has_lbound_contiguous_itvs.
have ? : has_ubound (contiguous_itvs P j).
  exact: has_ubound_contiguous_itvs.
have H1 : (contiguous_itvs1 P i) <= (contiguous_itvs2 P i).
  by rewrite has_bound_inf_sup.
have H2 : (contiguous_itvs1 P j) <= (contiguous_itvs2 P j).
  by rewrite has_bound_inf_sup.
have [->//|ij] := eqVneq i j.
move: H2; rewrite le_eqVlt => /predU1P[H2|H2].
  move: Pj0.
  by rewrite contiguous_ooitv// H2 set_itv_ge ?bnd_simp// => -[].
rewrite leNgt; apply/negP => abs.
have /trivIsetP/(_ i j Logic.I Logic.I ij) := @disjoint_contiguous_itvs _ P.
pose x := ((contiguous_itvs1 P j + contiguous_itvs2 P j))/2.
rewrite -subset0.
move=> /(_ x)[].
split.
  rewrite contiguous_ooitv//= in_itv/= /x.
  apply/andP; split.
    rewrite (le_lt_trans infsupi)//.
    by rewrite midf_lt//.
  rewrite (le_lt_trans _ abs)//.
  by rewrite midf_le// ltW.
rewrite contiguous_ooitv//= in_itv/= /x.
apply/andP; split.
  by rewrite midf_lt//.
by rewrite midf_lt.
Qed.

Lemma contiguous_itvs_sort (P : set R) p :
  has_lbound P -> has_ubound P ->
  [set` p] `<=` contiguous_itvs_support P ->
  sorted <=%R [seq contiguous_itvs1 P j | j <- p] ->
  sorted <=%R [seq contiguous_itvs2 P j | j <- p].
Proof.
case: p => // h t lbP ubP Pp sorted1.
apply/(sortedP 0) => i.
rewrite size_map [in X in X -> _]/= ltnS => ti.
rewrite (nth_map 0)//; first by rewrite /= ltnW.
rewrite (nth_map 0)//.
apply: contiguous_itvs_sort' => //.
  move: Pp => /(_ t`_i)/=.
  rewrite /contiguous_itvs_support/=.
  apply.
  rewrite inE; apply/orP; right.
  apply/(nthP 0).
  by exists i.
move/(sortedP 0) : sorted1 => /(_ i).
rewrite size_map [in X in (X -> _) -> _]/= ltnS => /(_ ti).
rewrite (nth_map 0)//.
  by rewrite /= ltnS ltnW.
by rewrite (nth_map 0).
Qed.
Import MeasurableR.
Lemma lebesgue_measure_setU_eq0 (A B : set R) : measurable A -> measurable B ->
  lebesgue_measure (A `|` B) = 0 -> lebesgue_measure A = 0 /\ lebesgue_measure B = 0.
Proof.
by move=> mA mB AB0; split; apply: subset_measure0 AB0 => //; exact: measurableU.
Qed.

Lemma lebesgue_measure_setU2_eq0 (A B C : set R) : measurable A -> measurable B ->
  measurable C ->
  lebesgue_measure (A `|` B `|` C) = 0 ->
  [/\ lebesgue_measure A = 0, lebesgue_measure B = 0 & lebesgue_measure C = 0].
Proof.
move=> mA mB mC.
move/lebesgue_measure_setU_eq0 => /(_ (measurableU _ _ mA mB) mC)[].
by move/lebesgue_measure_setU_eq0 => /(_ mA mB)[].
Qed.

Lemma lebesgue_measure_bigsetU_eq0 (I : eqType) (F : I -> set R) s :
  (forall i, measurable (F i)) ->
  lebesgue_measure (\big[setU/set0]_(i <- s) F i) = 0 ->
  forall i, i \in s -> lebesgue_measure (F i) = 0.
Proof.
move=> /= mF.
elim: s => // h t ih.
rewrite big_cons => /lebesgue_measure_setU_eq0.
move=> /(_ (mF h)) H i.
rewrite inE => /predU1P[->|ti].
  apply H.
  by apply: bigsetU_measurable.
apply: ih => //.
apply H.
by apply: bigsetU_measurable.
Qed.

Lemma lebesgue_measure_itvcc_eq0 (a b : R) : a <= b ->
  lebesgue_measure `[a, b] = 0 -> a = b.
Proof.
rewrite le_eqVlt => /predU1P[//|ab].
by rewrite lebesgue_measure_itv/= lte_fin ab -EFinD => -[] /subr0_eq.
Qed.

(* PR 2021 *)
Lemma infS (A B : set R) : has_inf A -> B !=set0 -> B `<=` A -> inf A <= inf B.
Proof.
Admitted.

Lemma finite_set_isolated (P : set R) : finite_set P ->
  forall p, P p -> (isolated P) p.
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
pose e : R := \big[minr/`|p - q|]_(i <- s | i != p) `|p - i|.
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

Lemma perfect_set_infinite (P : set R) : P !=set0 -> perfect_set P -> infinite_set P.
Proof.
move=> P0 psP finP.
have isoP : isolated P = set0 by move/perfectP : psP => -[].
case: P0 => p Pp.
apply/eqP : isoP.
apply/set0P.
exists p.
exact: finite_set_isolated.
Qed.

Lemma inf_contiguous_itvs1 (P : set R) r : P !=set0 -> compact P ->
  r \in contiguous_itvs_support P -> inf P <= contiguous_itvs1 P r.
Proof.
move=> P0 cP rP; apply: ge_inf.
- by move: cP; rewrite Rcompact_boundE/= => -[].
- apply: mem_contiguous_itvs1 => //.
  by move: rP; rewrite inE.
Qed.

Lemma sup_contiguous_itvs2 (P : set R) r : P !=set0 -> compact P ->
  r \in contiguous_itvs_support P -> contiguous_itvs2 P r <= sup P.
Proof.
move=> P0 cP rP; apply: ub_le_sup.
  by move: cP; rewrite Rcompact_boundE/= => -[].
apply: mem_contiguous_itvs2 => //.
by move: rP; rewrite inE.
Qed.

Lemma sup_contiguous_itvs1 (P : set R) r : P !=set0 -> compact P ->
  r \in contiguous_itvs_support P -> contiguous_itvs1 P r <= sup P.
Proof.
move=> P0 cP rP.
rewrite (le_trans _ (sup_contiguous_itvs2 _ _ rP))//.
by apply: contiguous_itvs1_le_contiguous_itvs2;
  move: cP; rewrite Rcompact_boundE/= => -[].
Qed.

Lemma inf_contiguous_itvs2 (P : set R) r : P !=set0 -> compact P ->
  r \in contiguous_itvs_support P -> inf P <= contiguous_itvs2 P r.
Proof.
move=> P0 cP rP.
rewrite (le_trans (inf_contiguous_itvs1 _ _ rP))//.
by apply: contiguous_itvs1_le_contiguous_itvs2;
  move: cP; rewrite Rcompact_boundE/= => -[].
Qed.

Lemma contiguous_infinite (a b : R) (P : set R) :
  P `<=` `[a, b] ->
  compact P ->
  P !=set0 ->
  lebesgue_measure P = 0 ->
  perfect_set P ->
  infinite_set (contiguous_itvs_support P).
Proof.
move=> Pab compactP P0 muP perfectP.
have closedP : closed P by case: perfectP.
pose U := cplt_hull P.
have openU : open U by apply: closed_open_cplt_hull.
have UE := open_disjoint_itv_bigcup openU.
move=> /finite_seqP_new[/= p up Pp].
have [p0|p0] := eqVneq p [::].
  have : contiguous_itvs_support P = set0.
    by rewrite Pp p0 -subset0 => x/=; rewrite inE.
  have := cplt_hull_contiguous_itvs closedP.
  rewrite -/U bigcup_contiguous_itvs_support.
  rewrite Pp p0 bigcup0// setD_eq0 => {}Pp _.
  have {}Pp : P = [set` Rhull P] by apply/seteqP; split => //; exact: sub_Rhull.
  move/is_intervalP : Pp => itv_P.
  have : ~ is_subset1 P.
    move/is_subset1_set1 => /(_ P0)Pr.
    move: perfectP.
    rewrite Pr.
    exact: perfect_set1.
  move/lebesgue_measure_gt0 => /(_ compactP itv_P P0).
  by rewrite muP ltxx.
have := bigcup_contiguous_itvs_fine compactP.
rewrite -/U => {}UE.
have {}UE : U = \big[setU/set0]_(k <- p)
    `](contiguous_itvs1 P k), (contiguous_itvs2 P k)[%classic.
  rewrite -bigcup_seq bigcup_mkcond UE; apply: eq_bigcupr => i _.
  case: ifPn => //.
  rewrite -Pp notin_setE.
  rewrite /contiguous_itvs_support/= => /nonemptyPn.
  rewrite /contiguous_itvs1 /contiguous_itvs2/= => ->/=.
  by rewrite inf0 sup0 set_itv_ge// bnd_simp ltxx.
pose unsorted_bnds := [seq (contiguous_itvs1 P i,
                            contiguous_itvs2 P i) | i <- p].
pose le1 := fun x y : R * R => x.1 <= y.1.
have total_le1 : total le1.
  move=> [x1 x2] [y1 y2].
  by rewrite /le1/= le_total.
pose sorted_bnds := sort le1 unsorted_bnds.
have [h hsorted_bnds] := perm_iota_sort le1 0 unsorted_bnds.
rewrite -/sorted_bnds => /= sorted_bndsE.
have {}UE : U = \big[setU/set0]_(k < size p)
    `](nth 0 sorted_bnds k).1, (nth 0 sorted_bnds k).2[%classic.
  rewrite UE.
  have pE : p = map (fun i => nth 0 p i) (iota 0 (size p)).
    by rewrite map_nth_iota ?subn0// drop0 take_size.
  rewrite [in LHS](perm_big [seq p`_i | i <- h])//=.
    rewrite {1}pE.
    apply: perm_map.
    by rewrite perm_sym (perm_trans hsorted_bnds)// size_map.
  rewrite big_map.
  apply/esym.
  rewrite -(big_mkord xpredT (fun k => `](sorted_bnds`_k).1, (sorted_bnds`_k).2[%classic)).
  rewrite (_ : size p = size sorted_bnds).
    by rewrite pE size_map size_iota size_sort size_map.
  rewrite -(@big_nth _ set0 setU _ 0 sorted_bnds xpredT (fun i => `]i.1, i.2[%classic)).
  rewrite sorted_bndsE big_map//.
  rewrite big_seq [in RHS]big_seq; apply: eq_bigr => /= i ih.
  have ip : (i < size p)%N.
    have := perm_mem hsorted_bnds => /(_ i).
    by rewrite ih mem_iota leq0n add0n/= size_map => <-.
  by rewrite (nth_map 0).
pose n := size p.
have PU : P = [set` Rhull P] `\` U.
  by rewrite /U /cplt_hull setDD setIidr//; exact: sub_Rhull.
have L3 : forall i, (i < (size p))%N ->
  exists2 j, (j < size p)%N & unsorted_bnds`_j = sorted_bnds`_i.
  move=> i0 i0p.
  have K1 : sorted_bnds`_i0 \in unsorted_bnds.
    (* TODO: too long! *)
    rewrite sorted_bndsE.
    rewrite (nth_map 0).
      by rewrite (perm_size hsorted_bnds) size_iota size_map (leq_trans i0p)// leq_pred.
    apply/(nthP 0).
    exists (h`_i0) => //.
    have : h`_i0 \in h.
      apply/(nthP 0); exists i0 => //.
      by rewrite (perm_size hsorted_bnds) size_iota size_map (leq_trans i0p)// leq_pred.
    by rewrite (perm_mem hsorted_bnds) mem_iota leq0n add0n/=.
  move: K1 => /(nthP 0)[j]; rewrite size_map => Hj HjE.
  by exists j.
have L4 : forall i, (i < (size p).-1)%N ->
  exists2 j, (j < size p)%N & unsorted_bnds`_j = sorted_bnds`_i.+1.
  move=> i0 i0p.
  have K2 : sorted_bnds`_i0.+1 \in unsorted_bnds.
    rewrite sorted_bndsE.
    rewrite (nth_map 0).
      rewrite (perm_size hsorted_bnds) size_iota size_map.
      by rewrite -(@prednK (size p))// lt0n size_eq0.
    apply/(nthP 0); exists (h`_i0.+1) => //.
    rewrite size_map.
    have : h`_i0.+1 \in h.
      apply/(nthP 0); exists i0.+1 => //.
      rewrite (perm_size hsorted_bnds) size_iota size_map.
      by rewrite -(@prednK (size p))// lt0n size_eq0.
    rewrite (perm_mem hsorted_bnds) mem_iota leq0n add0n/=.
    by rewrite size_map.
  move: K2 => /(nthP 0)[k]; rewrite size_map => Hk HkE.
  by exists k.
have L5 : forall i, (i < size p)%N ->
    exists2 j, (j \in p)%N &
      (sorted_bnds`_i) = (contiguous_itvs1 P j, contiguous_itvs2 P j).
    move=> i pi.
    have hih : nth 0 h i \in h.
      apply/(nthP 0); exists i => //.
      by rewrite (perm_size hsorted_bnds) size_iota size_map.
    exists (nth 0 p (nth 0 h i)) => //.
      apply/(nthP 0).
      exists (h`_i) => //.
      move: hih.
      by rewrite (perm_mem hsorted_bnds) mem_iota add0n leq0n/= size_map.
    rewrite sorted_bndsE (nth_map 0)//.
      by rewrite (perm_size hsorted_bnds)// size_iota size_map.
    rewrite (nth_map 0)//.
    move: hih.
    by rewrite (perm_mem hsorted_bnds) mem_iota add0n leq0n/= size_map.
have sorted_bnds_inj : forall i : nat, (i.+1 < size p)%N ->
  sorted_bnds`_i.+1 = sorted_bnds`_i -> False.
  move=> i ip.
  have ip' : (i < size p)%N.
    by rewrite (leq_trans _ ip)//.
  rewrite sorted_bndsE.
  rewrite (nth_map 0)//.
    by rewrite (perm_size hsorted_bnds) size_iota size_map.
  rewrite [in X in _ = X -> _](nth_map 0).
    by rewrite (perm_size hsorted_bnds) size_iota size_map.
  rewrite /unsorted_bnds/= => /eqP.
  rewrite nth_uniq.
    rewrite size_map.
    have : h`_i.+1 \in h.
      apply/(nthP 0); exists i.+1 => //.
      by rewrite (perm_size hsorted_bnds) size_iota size_map.
    rewrite (perm_mem hsorted_bnds) mem_iota leq0n add0n/=.
    by rewrite size_map.
    rewrite size_map.
    have : h`_i \in h.
      apply/(nthP 0); exists i => //.
      by rewrite (perm_size hsorted_bnds) size_iota size_map.
    rewrite (perm_mem hsorted_bnds) mem_iota leq0n add0n/=.
    by rewrite size_map.
    apply/(uniqP 0) => x y/=.
    rewrite !inE !size_map => xp yp Hxy.
    apply/eqP/negPn/negP => xy.
    rewrite !(nth_map 0)// in Hxy.
    have {}xy : p`_x != p`_y by rewrite (nth_uniq 0).
    have /trivIsetP/(_ _ _ Logic.I Logic.I xy) := @disjoint_contiguous_itvs _ P.
    rewrite (contiguous_ooitv).
      exact: (subset_has_ubound Pab).
      exact: (subset_has_lbound Pab).
    rewrite (contiguous_ooitv).
      exact: (subset_has_ubound Pab).
      exact: (subset_has_lbound Pab).
    case: Hxy => -> ->.
    rewrite setIid => /eqP.
    apply/negP/set0P.
    rewrite -(contiguous_ooitv).
      exact: (subset_has_ubound Pab).
      exact: (subset_has_lbound Pab).
    move: Pp.
    rewrite /contiguous_itvs_support/= => /(congr1 (fun x => x p`_y))/= ->.
    by apply/(nthP 0); exists y.
  have := perm_uniq hsorted_bnds.
  rewrite iota_uniq => hu.
  rewrite nth_uniq//.
    by rewrite (perm_size hsorted_bnds) size_iota size_map.
    by rewrite (perm_size hsorted_bnds) size_iota size_map.
  rewrite -addn1.
  rewrite -{2}(addn0 i).
  by rewrite eqn_add2l.
have sorted_bnds12 : forall i : nat, (i < (size p).-1)%N -> (sorted_bnds`_i).2 <= (sorted_bnds`_i.+1).1.
  move=> i pi.
  have pi' : (i < size p)%N by rewrite (leq_trans pi)// leq_pred.
  have ? : (i.+1 < size p)%N by rewrite -(@prednK (size p)) ?lt0n ?size_eq0.
  have H2 : (sorted_bnds`_i).1 <= (sorted_bnds`_i.+1).1.
    rewrite fst_map; first by rewrite size_sort size_map.
    rewrite fst_map; first by rewrite size_sort size_map.
    apply: le_sorted_leq_nth => //; last 2 first.
    - by rewrite inE size_map size_sort size_map (leq_trans pi)// leq_pred.
    - by rewrite inE/= size_map size_sort size_map.
    rewrite sorted_map.
    apply: sort_sorted => x y.
    exact: le_total.
  have H3 : (sorted_bnds`_i).2 <= (sorted_bnds`_i.+1).2.
    have [j Hj HjE] := L3 i pi'.
    have [k Hk HkE] := L4 i pi.
    rewrite -HjE -HkE !(nth_map 0)//=.
    apply: contiguous_itvs_sort' => //.
    by move: compactP; rewrite Rcompact_boundE/= => -[].
    by move: compactP; rewrite Rcompact_boundE/= => -[].
    suff: contiguous_itvs_support P p`_k by [].
    rewrite Pp/=.
    by apply/(nthP 0); exists k.
    move: H2.
    move: HjE; rewrite (nth_map 0)//=.
    move: HkE; rewrite (nth_map 0)//=.
    by move=> <- <-.
  have [j Hj HjE] := L3 i pi'.
  have [k Hk HkE] := L4 i pi.
  move: H2 H3.
  rewrite -HkE -HjE.
  rewrite !(nth_map 0)//= => H2 H3.
  have [jk|jk] := eqVneq (p`_j) (p`_k); last first.
    rewrite leNgt; apply/negP => i1i.
    pose m := ((contiguous_itvs1 P p`_k) + (contiguous_itvs2 P p`_j)) / 2.
    have : m \in contiguous_itvs P p`_j `&` contiguous_itvs P p`_k.
      rewrite contiguous_ooitv//.
      by move: compactP; rewrite Rcompact_boundE/= => -[].
      by move: compactP; rewrite Rcompact_boundE/= => -[].
      rewrite contiguous_ooitv//.
      by move: compactP; rewrite Rcompact_boundE/= => -[].
      by move: compactP; rewrite Rcompact_boundE/= => -[].
      rewrite !inE/= !in_itv/=; split.
        apply/andP; split.
          by rewrite /m (le_lt_trans H2)// midf_lt//.
        by rewrite /m midf_lt//.
      apply/andP; split.
        by rewrite /m midf_lt//.
      rewrite /m.
      rewrite (lt_le_trans _ H3)//.
      by rewrite midf_lt//.
    have /trivIsetP/(_ _ _ Logic.I Logic.I jk) := @disjoint_contiguous_itvs _ P.
    move=> ->.
    by rewrite in_set0.
  exfalso.
  move: jk => /eqP.
  rewrite nth_uniq// => /eqP jk; subst k.
  move: HjE.
  rewrite HkE.
  by apply: sorted_bnds_inj.
have {}UE : [set` Rhull P] `\` U = `[inf P, (nth 0 sorted_bnds 0).1]%classic
    `|` (\big[setU/set0]_(k < n.-1)
        `[(nth 0 sorted_bnds k).2, (nth 0 sorted_bnds k.+1).1]%classic)
    `|` `[(nth 0 sorted_bnds n.-1).2, sup P]%classic.
  rewrite [in LHS]UE.
  rewrite -[in LHS](@prednK (size p)); first by rewrite lt0n size_eq0.
  rewrite compact_Rhull//.
  have itv_neq0 x : x \in unsorted_bnds -> `]x.1, x.2[ !=set0.
    rewrite /= => /mapP[/= i ip ->/=].
    have : contiguous_itvs_support P i by rewrite Pp/=.
    rewrite /contiguous_itvs_support/=.
    rewrite -contiguous_ooitv//.
      exact: (subset_has_ubound Pab).
    exact: (subset_has_lbound Pab).
  have sort1 : [seq (sorted_bnds`_i).1 | i <- iota 0 (size p)] =
               sort <=%R [seq contiguous_itvs1 P i | i <- p].
    rewrite (map_comp fst).
    rewrite map_nth_iota.
      by rewrite subn0 size_sort size_map.
    rewrite drop0.
    rewrite (_ : size p = size sorted_bnds)//.
      by rewrite size_sort size_map.
    rewrite take_size.
    rewrite /sorted_bnds.
    rewrite -sort_map.
    congr sort.
    rewrite /unsorted_bnds.
    rewrite -(map_comp fst)/=.
    by apply: eq_map => x/=.
  have H1 : sorted <=%R [seq (sorted_bnds`_i).1 | i <- iota 0 (size p)].
    rewrite sort_sorted_fst_iota//; last first.
      by rewrite /sorted_bnds size_sort size_map.
    by apply: sort_sorted; exact: total_le1.
  rewrite (@setD_bigcup_itvoo _ _ _ (fun k => (sorted_bnds`_k).1)
                              (fun k => (sorted_bnds`_k).2))//; last 4 first.
  - move=> i.
    rewrite prednK; first by rewrite lt0n size_eq0.
    move=> ip.
    have [j jp ij] := L5 _ ip.
    rewrite ij -compact_Rhull//.
    apply/sub_Rhull => /=.
    apply: mem_contiguous_itvs1 => //.
    rewrite contiguous_ooitv//.
      exact: (subset_has_ubound Pab).
      exact: (subset_has_lbound Pab).
    have : (contiguous_itvs1 P j, contiguous_itvs2 P j) \in unsorted_bnds.
      rewrite -ij sorted_bndsE (nth_map 0).
        by rewrite (perm_size hsorted_bnds)// size_iota size_map.
      apply/(nthP 0); exists (nth 0 h i) => //.
      rewrite size_map.
      have : nth 0 h i \in h.
        apply/(nthP 0); exists i => //.
        by rewrite (perm_size hsorted_bnds) size_iota size_map.
      by rewrite (perm_mem hsorted_bnds) mem_iota add0n leq0n/= size_map.
    by move/itv_neq0 => /=.
  - (* same code as previous case *) move=> i.
    rewrite prednK; first by rewrite lt0n size_eq0.
    move=> ip.
    have [j jp ij] := L5 _ ip.
    rewrite ij -compact_Rhull//.
    apply/sub_Rhull => /=.
    apply: mem_contiguous_itvs2 => //.
    rewrite contiguous_ooitv//.
      exact: (subset_has_ubound Pab).
      exact: (subset_has_lbound Pab).
    have : (contiguous_itvs1 P j, contiguous_itvs2 P j) \in unsorted_bnds.
      rewrite -ij sorted_bndsE (nth_map 0).
        by rewrite (perm_size hsorted_bnds)// size_iota size_map.
      apply/(nthP 0); exists (nth 0 h i) => //.
      rewrite size_map.
      have : nth 0 h i \in h.
        apply/(nthP 0); exists i => //.
        by rewrite (perm_size hsorted_bnds) size_iota size_map.
      by rewrite (perm_mem hsorted_bnds) mem_iota add0n leq0n/= size_map.
    by move/itv_neq0 => /=.
  - by rewrite prednK; first by rewrite lt0n size_eq0.
  - rewrite prednK; first by rewrite lt0n size_eq0.
    pose q := [seq nth 0 p i | i <- h].
    have pq : size q = size p.
      by rewrite /q size_map (perm_size hsorted_bnds) size_iota size_map.
    have [qE1 qE2] :
        [seq (sorted_bnds`_i).1 | i <- iota 0 (size p)] =
        [seq contiguous_itvs1 P i | i <- q] /\
        [seq (sorted_bnds`_i).2 | i <- iota 0 (size p)] =
        [seq contiguous_itvs2 P i | i <- q].
      split.
        rewrite [in LHS]sorted_bndsE.
        rewrite (map_comp fst).
        rewrite map_nth_iota.
          by rewrite size_map subn0 (perm_size hsorted_bnds) size_iota size_map.
        rewrite drop0.
        rewrite (_ : size p = size ([seq unsorted_bnds`_i | i <- h])).
          by rewrite size_map (perm_size hsorted_bnds) size_iota size_map.
        rewrite take_size.
        rewrite -(map_comp fst)/=.
        rewrite -map_comp/=.
        apply/eq_in_map => // x/= zh.
        rewrite /unsorted_bnds/=.
        rewrite (nth_map 0)//=.
        rewrite -pq size_map.
        move: zh.
        rewrite (perm_mem hsorted_bnds) mem_iota leq0n add0n/= size_map.
        by rewrite (perm_size hsorted_bnds) size_iota size_map.
      rewrite [in LHS]sorted_bndsE.
      rewrite (map_comp snd).
      rewrite map_nth_iota.
        by rewrite size_map subn0 (perm_size hsorted_bnds) size_iota size_map.
      rewrite drop0.
      rewrite (_ : size p = size ([seq unsorted_bnds`_i | i <- h])).
        by rewrite size_map (perm_size hsorted_bnds) size_iota size_map.
      rewrite take_size.
      rewrite -(map_comp snd)/=.
      rewrite -map_comp/=.
      apply/eq_in_map => // x/= zh.
      rewrite /unsorted_bnds/=.
      rewrite (nth_map 0)//=.
      rewrite -pq size_map.
      move: zh.
      rewrite (perm_mem hsorted_bnds) mem_iota leq0n add0n/= size_map.
      by rewrite (perm_size hsorted_bnds) size_iota size_map.
    rewrite qE2.
    apply: contiguous_itvs_sort => //.
    by move: compactP; rewrite Rcompact_boundE => -[].
    by move: compactP; rewrite Rcompact_boundE => -[].
    have ->// : [set` q] = [set` p].
    apply/seteqP; split.
      move=> /=r /mapP[/= i].
      rewrite (perm_mem hsorted_bnds) mem_iota leq0n/= add0n.
      rewrite size_map => pi ->.
      by apply/(nthP 0); exists i.
    move=> /= i /(nthP 0)[j jp <-].
    apply/mapP; exists j => //.
    rewrite (perm_mem hsorted_bnds) mem_iota leq0n/= add0n.
    by rewrite size_map.
    by rewrite Pp.
    by rewrite -qE1.
move: UE.
have : [set` Rhull P] `\` U = P.
  rewrite /U.
  rewrite /cplt_hull.
  rewrite setDD.
  rewrite setIidr//.
  exact: sub_Rhull.
move=> -> UE.
move: muP.
rewrite UE => muP.
have L6 : [/\ inf P = (sorted_bnds`_0).1,
       (forall k, (k < n.-1)%N -> (sorted_bnds`_k).2 = (sorted_bnds`_k.+1).1) &
       (sorted_bnds`_n.-1).2 = sup P].
  split.
  - apply: lebesgue_measure_itvcc_eq0.
    + have [j jp j0] : exists2 j : nat, (j < size p)%N & unsorted_bnds`_j = sorted_bnds`_0.
        by apply: L3 => //; rewrite lt0n size_eq0.
      rewrite -j0 (nth_map 0)//=.
      apply: inf_contiguous_itvs1 => //.
      by rewrite Pp inE/=; exact/mem_nth.
    + move/lebesgue_measure_setU2_eq0 : muP => /(_ _ )[]//.
      apply: bigsetU_measurable => /= i _.
      exact: measurable_itv.
  - move=> k kn1.
    apply: lebesgue_measure_itvcc_eq0; last first.
      move/lebesgue_measure_setU2_eq0 : muP => /(_ _ )[]//.
        apply: bigsetU_measurable => /= i _.
        exact: measurable_itv.
      move=> _ + _.
      move/lebesgue_measure_bigsetU_eq0 => /(_ _ (Ordinal kn1)).
      apply => //=.
      by rewrite mem_index_enum.
    + rewrite leNgt; apply/negP => kk1.
      have [j jp j0] : exists2 j, (j < size p)%N & unsorted_bnds`_j = sorted_bnds`_k.
        apply: L3 => //.
        by rewrite (leq_trans kn1)// leq_pred.
      have [l lp l0] : exists2 j, (j < size p)%N & unsorted_bnds`_j = sorted_bnds`_k.+1.
        apply: L3 => //.
        rewrite -/n -(@prednK n).
          by rewrite  lt0n size_eq0.
        by rewrite ltnS.
      have [jl|jl] := eqVneq j l.
        move: j0; rewrite jl l0.
        apply: sorted_bnds_inj.
        rewrite -/n -(@prednK n).
          by rewrite  lt0n size_eq0.
        by rewrite ltnS.
      have : (sorted_bnds`_k.+1).1 \notin `](sorted_bnds`_k).1, (sorted_bnds`_k).2[.
        rewrite -l0 -j0.
        rewrite fst_map ?size_sort ?size_map//.
        rewrite fst_map ?size_sort ?size_map//.
        rewrite snd_map ?size_sort ?size_map//.
        rewrite (nth_map 0)//= ?size_sort ?size_map//.
        do ! rewrite (nth_map 0)//= ?size_sort ?size_map//.
        apply: contiguous_itvs1_notin' => //.
        have : [set` p] p`_l by apply/(nthP 0); exists l.
        by rewrite -Pp/=.
        rewrite nth_uniq//.
        by rewrite eq_sym.
      rewrite in_itv/= negb_and kk1 orbF.
      move=> /negP; apply.
      have Hk1 : (sorted_bnds`_k).1 <= (sorted_bnds`_k.+1).1.
        rewrite -/(le1 _ _).
        apply/sorted_leq_nth => //.
        by move=> u v w; rewrite /le1; exact: le_trans.
        by move=> x; rewrite /le1; exact: lexx.
        by apply: sort_sorted.
        by rewrite inE size_sort size_map (leq_trans kn1)// leq_pred.
        by rewrite inE size_sort size_map -/n -(@prednK n) ?lt0n ?size_eq0//.
      have Hk2 : (sorted_bnds`_k).2 <= (sorted_bnds`_k.+1).2.
        rewrite -l0 -j0.
        do 2 rewrite (nth_map 0)//= ?size_sort ?size_map//.
        apply: contiguous_itvs_sort'.
        by move: compactP; rewrite Rcompact_boundE => /= -[].
        by move: compactP; rewrite Rcompact_boundE => /= -[].
        have : [set` p] p`_l by apply/(nthP 0); exists l.
        by rewrite -Pp/=.
        move: Hk1.
        rewrite -j0 -l0.
        by do 2 rewrite (nth_map 0)//= ?size_sort ?size_map//.
      rewrite lt_neqAle Hk1 andbT.
      apply/eqP => {}Hk1.
      move: kk1.
      rewrite ltNge => /negP; apply.
      by apply: sorted_bnds12 => //.
  - apply: lebesgue_measure_itvcc_eq0.
    + have [j jp j0] : exists2 j : nat, (j < size p)%N & unsorted_bnds`_j = sorted_bnds`_n.-1.
        by apply: L3 => //; rewrite prednK// lt0n size_eq0.
      rewrite -j0 (nth_map 0)//=.
      apply: sup_contiguous_itvs2 => //.
      by rewrite Pp inE; exact/mem_nth.
    move/lebesgue_measure_setU2_eq0 : muP => /(_ _ )[]//.
    by apply: bigsetU_measurable => /= i _; exact: measurable_itv.
have {}UE : P = inf P |` \big[setU/set0]_(k < n.-1) [set (sorted_bnds`_k).2] `|` [set sup P].
  rewrite [in LHS]UE; congr (_ `|` _ `|` _).
  - case: L6 => <- _ _.
    by rewrite set_itv1.
  - apply: eq_bigr => /= i _.
    case: L6 => _ L6 _.
    rewrite L6//=.
    by rewrite set_itv1.
  - case: L6 => _ _ <-.
    by rewrite set_itv1.
have : finite_set P.
  rewrite UE !finite_setU.
  split => //; split => //.
  elim/big_ind : _ => // A B finA finB.
  by rewrite finite_setU.
exact: perfect_set_infinite.
Qed.

Lemma contiguous_itvs_support0 (Z : set R) :
  ~ closed Z -> contiguous_itvs_support Z = set0.
Proof.
move=> ncZ.
rewrite /contiguous_itvs_support.
rewrite -set_false.
apply: eq_set => x; rewrite inE.
rewrite propeqE falseE; split => //.
move/set0P/negP; apply/negP/eqP.
rewrite /contiguous_itvs.
by case : (pselect (closed Z)).
Qed.

Lemma contiguous_itvs_nonempty (Z : set R) :
  Z != setT ->
   contiguous_itvs_support Z !=set0 -> Z !=set0.
Proof.
move=> nZT [n [x cgitvZx]].
have cZ : closed Z.
  apply: contrapT => /contiguous_itvs_support0.
  by apply/eqP/negP/negP/set0P; exists n; exists x.
apply/set0P/negP => /eqP Z0.
have : cplt_hull Z !=set0.
  rewrite cplt_hull_contiguous_itvs//.
  by exists x, n.
apply/set0P/negP/negPn/eqP; rewrite Z0; exact: cplt_hull0.
Qed.

Lemma contiguous_itvs_set0 (i : nat) :
  @contiguous_itvs R set0 i = set0.
Proof.
apply/eqP/not_notP; move/negP/set0P => -[x i0].
have := @cplt_hull_set0 R.
move/eqP; apply/negP/set0P.
exists x.
rewrite cplt_hull_contiguous_itvs; first exact: closed0.
by exists i.
Qed.

Lemma contiguous_itvs_support_not_subset1 (Z : set R) n :
  contiguous_itvs_support Z n ->
  ~ is_subset1 (contiguous_itvs Z n).
Proof.
move/(is_subset1_set1) => H /H {}H.
apply: (@set1_not_open _ (xget point (contiguous_itvs Z n))).
rewrite -H.
exact: open_contiguous_itvs.
Qed.

End contiguous_intervals_support.

Section lemma4_preliminaries.
Context {R : realType}.

Lemma eq_Rhull_itvccP A (a b : R) :
  Rhull A = `[a, b] <->
  [/\ has_lbound A, A (inf A) & inf A = a] /\
  [/\ has_ubound A, A (sup A) & sup A = b].
Proof.
split.
- rewrite /Rhull.
  case: ifP => // /asboolP haslbA.
  case: ifP => // /asboolP hasubA.
  have [/[dup]infP /asboolP -> /= |/asboolF -> //] := pselect (A (inf A)).
  have [/[dup]supP /asboolP -> /= |/asboolF -> //] := pselect (A (sup A)).
  case => infPa supPb.
  by split; split.
- move=> [[haslbA Ainf infa] [hasubA Asup supa]].
  rewrite /Rhull.
  move/asboolP: haslbA ->; move/asboolP: hasubA ->.
  move/asboolP: Ainf ->; move/asboolP: Asup ->.
  by rewrite infa supa.
Qed.

Lemma interval_ooS (A : set R) : inf A <= sup A -> `](inf A), (sup A)[ `<=` [set` Rhull A].
Proof.
move=> infsup r/= rA.
rewrite /Rhull.
case: ifPn => // lA.
  case: ifPn => // uA.
    rewrite !in_itv/= negbK.
    have [Ainf|Ainf]/= := boolP (`[< A (inf A) >]);
      have [Asup|Asup]/= := boolP (`[< A (sup A) >]); by rewrite !(itvP rA).
  rewrite !in_itv/= andbT.
  have [Asup|Asup]/= := boolP (`[< A (inf A) >]); by rewrite !(itvP rA).
case: ifPn => // uA.
rewrite in_itv/= negbK.
have [Asup|Asup]/= := boolP (`[< A (sup A) >]); by rewrite !(itvP rA).
Qed.

Local Open Scope ereal_scope.

Lemma interval_ooS_old (A : interval R) : A.1 <= A.2 -> `](fine A.1), (fine A.2)[ `<=` [set` A].
Proof.
move: A => [r s].
move: r => [[|]r|[|]]; move: s => [[|]s|[|]]//= rs x/=; rewrite ?in_itv//=.
- by move=> /andP[/ltW -> ->].
- by move=> /andP[/ltW -> /ltW ->].
- by move=> /andP[/ltW ->].
- by move=> /andP[-> /ltW ->].
- by move=> /andP[->].
- by move=> /andP[_ ->].
- by move=> /andP[_ /ltW ->].
- by move=> /andP[] /lt_trans /[apply]; rewrite ltxx.
- by move=> /andP[] /lt_trans /[apply]; rewrite ltxx.
Qed.

Lemma Rull_fst_snd (A : set R) : (Rhull A).1 <= (Rhull A).2.
Proof.
rewrite /Rhull; case: ifPn => /asboolP lA; case: ifPn => // /asboolP uA /=.
- by rewrite lee_fin has_bound_inf_sup//; exact/set0P.
- by rewrite leey.
- by rewrite leNye.
Qed.

(* TODO: PR *)
Lemma hasNlb_ereal_inf (A : set R) :
  ~ has_lbound A -> A !=set0 -> ereal_inf (EFin @` A) = -oo.
Proof.
move=> hasNlbA A0.
rewrite ereal_infEN.
rewrite [X in - ereal_sup X = _](_ : _ =
  (EFin @` (-%R @` A))).
  rewrite eqEsubset; split.
  - move=> _ [_ [r Ar <-] <-].
    by exists (- r)%R.
  - move=> _ [_ [r Ar <-] <-].
    by exists r%:E.
rewrite hasNub_ereal_sup//.
- by rewrite -has_lb_ubN.
- exact: image_nonempty.
Qed.

Lemma trivIset_contiguous_itvs (P : set R) :
  has_lbound P -> has_ubound P ->
  let a_ := contiguous_itvs1 P in
  let b_ := contiguous_itvs2 P in
  trivIset [set: nat] (fun i : nat => `]((a_ i)), ((b_ i))[%classic).
Proof.
move=> lP uP.
rewrite /= /contiguous_itvs1 /contiguous_itvs2.
apply/trivIsetP => i j _ _ ij.
have /trivIsetP/(_ i j Logic.I Logic.I ij) := @disjoint_contiguous_itvs _ P.
apply: subsetI_eq0. (* TODO: generalize this lemma to trivIset *)
- have /is_intervalP H := @is_interval_contiguous_itvs _ P i.
  rewrite [X in _ `<=` X]H.
   apply: interval_ooS.
   rewrite has_bound_inf_sup//.
   by apply: has_lbound_contiguous_itvs.
   by apply: has_ubound_contiguous_itvs.
- have /is_intervalP H := @is_interval_contiguous_itvs _ P j.
  rewrite [X in _ `<=` X]H.
  apply: interval_ooS.
  rewrite has_bound_inf_sup//.
    exact: has_lbound_contiguous_itvs.
  exact: has_ubound_contiguous_itvs.
Qed.

End lemma4_preliminaries.


(*
Z : set R
contiguous_itvs Z :
[c   = c_0, d_0 = a_0]  ]a_0, b_0[
[c_1 = b_0, d_1 = a_1]  ]a_1, b_1[
[c_2 = b_1, d_2 = a_2]  ]a_2, b_2[
...
[c_n.-1 = b_n.-2, d_n.-1 = a_n.-1] ]a_n.-1, b_n.-1[
[c_n    = b_n.-1, d_n = a_n]       ]a_n, b_n[
[c_n.+1 = b_n, d_n.+1 = d]
*)

Module ContItvs.
Section contiguous_itvs.
Context {R : realType} (Z : set R) (a b : R) (lbZ : has_lbound Z)
  (ubZ : has_ubound Z).
Let supp := contiguous_itvs_support Z.
Variable h1 : {splitbij [set: nat] >-> supp}.
Let A n := contiguous_itvs1 Z (h1 n).
Let B n := contiguous_itvs2 Z (h1 n).

Let seq_b := ListOfBounds.seq_b A B.

Let A_lt_B i : A i < B i.
Proof.
apply: contiguous_itvs1_lt_contiguous_itvs2 => //.
have [+ _ _] := @bij _ _ _ _ h1.
by rewrite /set_fun => /(_ i Logic.I).
Qed.

Lemma trivIsetAB : trivIset [set: nat] (fun i => `]A i, B i[%classic).
Proof.
apply/trivIsetP => i j _ _ ij.
have /trivIsetP := trivIset_contiguous_itvs lbZ ubZ.
move=> /(_ (h1 i) (h1 j)); apply => //.
contra: ij => ij.
have [_ + _] := @bij _ _ _ _ h1.
by apply => //; rewrite in_setT.
Qed.

Let c := inf Z.
Let d := sup Z.
Let a_ := OrderedBounds.a_ A B d.
Let b_ := OrderedBounds.b_ A B d.

Let ABcd i : `]A i, B i[ `<=` `[c, d].
Proof.
rewrite -contiguous_ooitv//.
apply: (@subset_trans  _ [set` Rhull Z]).
  apply: (subset_trans (@contiguous_itvsS _ _ _)).
  exact: cplt_hull_subset_Rhull.
apply: subset_itv.
  rewrite ifT; first exact/asboolP.
  by have [_|_] := boolP `[< (Z (inf Z)) >]; rewrite bnd_simp.
rewrite ifT; first exact/asboolP.
by have [_|_] := boolP `[< (Z (sup Z)) >]; rewrite bnd_simp.
Qed.

Lemma inf_le_a : Z !=set0 -> forall n i, c <= a_ n i.
Proof.
move=> Z0.
have [|subZ] := pselect (is_subset1 Z); last first.
  apply: OrderedBounds.lb_A_a => //.
    exact: has_bound_inf_sup.
  move=> i; rewrite -/c.
  suff: `[c, d]%classic (A i) by rewrite /= => /itvP[->].
  have /closureS := @ABcd i.
  rewrite closure_itvoo// closure_neitv_cc//.
    exact: has_bound_not_subset1_inf_sup.
  by apply => /=; rewrite bound_itvE ltW.
move/is_subset1P => -[Z0'|[z Zz]].
  absurd.
  by apply/eqP/set0P : Z0'.
have := @ABcd O.
rewrite /c /d Zz sup1 inf1 set_itv1 => /subset_set1[abs|abs].
  absurd : abs.
  apply/set0P; exists ((A 0 + B 0) / 2).
  by rewrite /= !in_itv/= !midf_lt.
absurd.
suff: open `]A 0, B 0[%classic.
  rewrite abs.
  exact: set1_not_open.
exact: itv_open.
Qed.

Lemma b_le_sup : Z !=set0 -> forall n i, b_ n i <= d.
Proof.
move=> Z0.
have [|subZ] := pselect (is_subset1 Z); last first.
  move=> n i.
  apply: OrderedBounds.up_B_b => // i0; rewrite -/c.
  suff: `[c, d]%classic (B i0) by rewrite /= => /itvP[->].
  have /closureS := @ABcd i0.
  rewrite closure_itvoo// closure_neitv_cc//.
    exact: has_bound_not_subset1_inf_sup.
  by apply => /=; rewrite bound_itvE ltW.
move/is_subset1P => -[Z0'|[z Zz]].
  absurd.
  by apply/eqP/set0P : Z0'.
have := @ABcd O.
rewrite /c /d Zz sup1 inf1 set_itv1 => /subset_set1[abs|abs].
  absurd : abs.
  apply/set0P; exists ((A 0 + B 0) / 2).
  by rewrite /= !in_itv/= !midf_lt.
absurd.
suff: open `]A 0, B 0[%classic.
  rewrite abs.
  exact: set1_not_open.
exact: itv_open.
Qed.

Lemma inf_le_b n i : Z !=set0 -> c <= b_ n i.
Proof.
move=> Z0; rewrite (@le_trans _ _ (a_ n i)) ?inf_le_a//.
by rewrite OrderedBounds.a_le_b.
Qed.

Lemma b_le_a : compact Z -> Z !=set0 -> forall n i, b_ n i <= a_ n i.+1.
Proof.
move=> compactZ Z0 n i.
apply (@OrderedBounds.b_le_a _ _ _ d) => //; first exact: trivIsetAB.
move=> j.
apply: sup_contiguous_itvs2 => //.
have : h1 j \in supp.
  apply/mem_set.
  have [+ _ _] := @bij _ _ _ _ h1.
  exact.
by rewrite inE.
Qed.

Lemma a_le_sup : Z !=set0 -> forall n i, a_ n i <= d.
Proof.
move=> Z0 n i.
rewrite (@le_trans _ _ (b_ n i)) ?b_le_sup//.
by rewrite OrderedBounds.a_le_b.
Qed.

Local Notation c_ := (OrderedBounds.c_ A B c d).
Local Notation d_ := (OrderedBounds.d_ A B c d).

Lemma inf_le_d : Z !=set0 -> forall n i, c <= d_ n i.
Proof. by move=> Z0 n i; rewrite OrderedBounds.daE inf_le_a. Qed.

Lemma d_le_sup : Z !=set0 -> forall n i, d_ n i <= d.
Proof. by move=> Z0 n i; rewrite OrderedBounds.daE a_le_sup. Qed.

Lemma c_le_d : compact Z -> Z !=set0 -> forall n i, c_ n i <= d_ n i.
Proof.
move=> compactZ Z0 n i.
rewrite OrderedBounds.cbE OrderedBounds.daE.
by case: i => /=[|i]; [exact: inf_le_a|exact: b_le_a].
Qed.

Lemma c_le_sup : Z !=set0 -> forall n i, c_ n i <= d.
Proof.
move=> Z0 n i.
rewrite OrderedBounds.cbE; case: ifPn => [_|i0]; first exact: has_bound_inf_sup.
exact: b_le_sup.
Qed.

Lemma inf_le_c n i : Z !=set0 -> c <= c_ n i.
Proof.
move=> Z0; rewrite OrderedBounds.cbE; case: ifPn => // i0.
rewrite (@le_trans _ _ (a_ n i.-1)) ?inf_le_a//.
by rewrite OrderedBounds.a_le_b.
Qed.

Lemma sorted_c n : Z !=set0 -> sorted <=%R (OrderedBounds.seq_c A B c d n).
Proof.
move=> Z0; apply/(sortedP d) => j; rewrite size_tuple ltnS => jn.
rewrite -!/(c_ _ _) !OrderedBounds.cbE -/b_/=.
case: ifPn => j0.
  exact: inf_le_b.
apply/le_sorted_leq_nth => //=; rewrite ?inE/= ?size_tuple//.
- by apply: OrderedBounds.sorted_seq_b => //; exact: trivIsetAB.
- by rewrite prednK ? lt0n// ltnW.
- by rewrite leq_pred.
Qed.

Lemma sorted_d n : Z !=set0 -> sorted <=%R (OrderedBounds.seq_d A B c d n).
Proof.
move=> Z0; apply/(sortedP d) => j; rewrite size_tuple ltnS => jn.
rewrite -!/(d_ _ _) !OrderedBounds.daE -/a_.
have [{}jn|j1n] := eqVneq j.+1 n.
  by rewrite jn [leRHS]OrderedBounds.a_default// a_le_sup.
apply/le_sorted_leq_nth => //=; rewrite ?inE/= ?size_tuple//.
  exact: ListOfBounds.sorted_seq_a.
by rewrite ltn_neqAle j1n.
Qed.

Lemma Zcd n : c < d -> compact Z -> Z !=set0 ->
  Z `<=` \bigcup_(i < n.+1) `[c_ n i, d_ n i]%classic.
Proof.
move=> cd cZ Z0.
suff : [set` Rhull Z] `\` \bigcup_(i < n.+1) `[c_ n i, d_ n i]%classic
  `<=` cplt_hull Z.
  rewrite -subset_setCS//; first  exact: sub_Rhull.
  move=> x [i iltn2]/=.
  rewrite compact_Rhull// !in_itv/= -/c -/d.
  move=> /andP[cx xd]; apply/andP; split.
    apply: le_trans cx.
    rewrite OrderedBounds.cbE; case: i iltn2 xd => //= i.
    rewrite ltnS => iltn1 _.
    apply: (@le_trans _ _ (OrderedBounds.a_ A B d n i)).
      exact: inf_le_a.
    exact: OrderedBounds.a_le_b.
  by rewrite (le_trans xd)// d_le_sup.
apply: (@subset_trans _ (\bigcup_(i < n) `]a_ n i, b_ n i[%classic)).
  destruct n.
    rewrite 2!bigcup_mkord big_ord0 big_ord_recl/= big_ord0 setU0.
    rewrite OrderedBounds.cbE/=.
    rewrite OrderedBounds.daE/=.
    rewrite OrderedBounds.a_default//.
    rewrite compact_Rhull//.
    by rewrite setDv.
  move=> x [hZx].
  rewrite {1}/bigcup/= exists2E; move/forallNP => ncdx.
  have has_b : has (> x) (seq_b n.+1).
    apply/(has_nthP d).
    exists n; first by rewrite size_tuple.
    have := ncdx n.+1.
      rewrite ltnSn => /andP; rewrite andTb.
      rewrite in_itv/= negb_and -!ltNge => /orP[|].
      by rewrite OrderedBounds.cbE.
    rewrite OrderedBounds.daE.
    rewrite -/(a_ n.+1 n.+1) /a_ OrderedBounds.a_default//.
    rewrite ltNge => /negP.
    by have := hZx; rewrite compact_Rhull//= in_itv/= => /andP[].
  (* x < b_ n k となる最小のk (remark: sorted <=%R (seq_b n)) *)
  pose k := find (> x) (seq_b n.+1).
  have kn1 : (k < n.+1)%N  by move: has_b; rewrite has_find size_tuple.
  exists k => //=.
  rewrite in_itv/=; apply/andP; split; last by rewrite nth_find.
  have [k0|] := eqVneq k 0.
    rewrite k0 ltNge; apply/negP => xan0.
    apply: (ncdx 0); split => //; rewrite in_itv OrderedBounds.cbE OrderedBounds.daE/=.
    apply/andP; split => //.
    by move: hZx; rewrite compact_Rhull//= in_itv/= => /andP[].
  rewrite -leqn0 -ltnNge => k0.
  rewrite ltNge; apply/negP => xank.
  apply: (ncdx k); split; first by rewrite ltnS ltnW.
  rewrite in_itv/= OrderedBounds.cbE OrderedBounds.daE ifF.
    by apply/negP/negP; rewrite -leqn0 -ltnNge.
  apply/andP; split => //.
  rewrite leNgt; apply/negP/negP; apply: negbT.
  apply: before_find; rewrite -/k.
  by rewrite ltn_predL.
rewrite cplt_hull_contiguous_itvs//; first exact: compact_closed.
rewrite bigcup_contiguous_itvs_support.
rewrite (_: \bigcup_(k in supp) contiguous_itvs Z k =
            \bigcup_k contiguous_itvs Z (h1 k)).
  have [funh1 injh1 surjh1] := @bij _ _ _ _ h1.
  by rewrite (reindex_bigcup _ _ _ _ funh1 surjh1).
move=> x [i /= iltn].
rewrite /a_ /b_ OrderedBounds.anth OrderedBounds.bnth.
have [-> -> _] := ListOfBounds.nth_abiE A B d iltn.
rewrite -!OrderedBounds.idxE => xAB.
exists (OrderedBounds.idx A B n i) => //.
by rewrite contiguous_ooitv.
Qed.

Lemma citvScd_tmp n x : compact Z -> Z !=set0 ->
  contiguous_itvs Z (h1 n) x ->
  forall m, (m <= n)%N ->
  exists2 p, (p < m.+1)%N & x \in `[c_ m p, d_ m p].
Proof.
move=> cZ X0 xn m nm.
have hasxd : has (> x) (OrderedBounds.seq_d A B c d m).
  apply/hasP.
  exists d.
    have {1}<- : d_ m m = d.
      by rewrite OrderedBounds.daE OrderedBounds.a_default.
    by rewrite mem_nth// size_tuple.
  have := xn.
  move/contiguous_itvsS.
  by move/cplt_hull_lt_sup => /(_ ubZ).
set p := find (> x) (OrderedBounds.seq_d A B c d m).
have pE : p = find (> x) (OrderedBounds.seq_d A B c d m) by [].
have pltm2 : (p < m.+1)%N.
  rewrite -(size_tuple (OrderedBounds.seq_d A B c d m)).
   by rewrite -has_find.
exists p => //.
rewrite in_itv/=; apply/andP; split; last first.
  exact/ltW/nth_find.
case: p pE pltm2.
  rewrite OrderedBounds.cbE/=.
  have := xn.
  move/contiguous_itvsS.
  move/cplt_hull_subset_Rhull.
  by rewrite compact_Rhull//= => /itvP ->.
move=> p pE p1ltm2.
rewrite leNgt; apply/negP.
rewrite OrderedBounds.cbE/= OrderedBounds.bnth.
have pltm1 : (p < m)%N.
  by rewrite ltnS in p1ltm2.
have : d_ m p < x.
  rewrite ltNge le_eqVlt; apply/negP => /predU1P.
  apply/not_orP; split.
    rewrite OrderedBounds.daE => xamp.
    move: (xn).
    rewrite xamp.
    rewrite contiguous_ooitv//= in_itv/= => /andP[_ ].
    rewrite -/(B _).
    rewrite /a_.
    rewrite OrderedBounds.anth.
    have [-> _] := ListOfBounds.nth_abiE A B d pltm1.
    rewrite -OrderedBounds.idxE => idxmpm1 AmpBn.
    have := @disjoint_contiguous_itvs _ Z.
    move/trivIsetP/(_ (h1 (OrderedBounds.idx A B m p)) (h1 n)).
    move/(_ I I).
    (* lemma *)
    have pn : h1 (OrderedBounds.idx A B m p) != h1 n.
      have [_ injh1 _] := @bij _ _ _ _ h1.
      apply/eqP.
      move/injh1; rewrite inE/= => /(_ I I).
      apply/eqP.
      rewrite neq_ltn; apply/orP; left.
      by rewrite (ltn_leq_trans idxmpm1)// ltnW.
    move/(_ pn).
    move/eqP; apply/negP/set0P.
    have : A n < B (OrderedBounds.idx A B m p).
      apply: (@lt_trans _ _ x).
        move: xn.
        by rewrite contiguous_ooitv//= => /itvP ->.
      rewrite xamp /a_ OrderedBounds.anth.
      have [-> _ _] := ListOfBounds.nth_abiE A B d pltm1.
      rewrite -OrderedBounds.idxE.
      apply: contiguous_itvs1_lt_contiguous_itvs2 => //.
      suff: supp (h1 (OrderedBounds.idx A B m p)) by [].
      have [+ _ _] := @bij _ _ _ _ h1.
      by apply.
    exists ((A (OrderedBounds.idx A B m p) + B n) / 2); split.
      rewrite contiguous_ooitv//= in_itv/=.
      rewrite midf_lt//=.
      rewrite -/(B (OrderedBounds.idx A B m p)) mulrDl.
      rewrite (splitr (B (OrderedBounds.idx A B m p))).
      apply: ltr_leD.
        by rewrite ltr_pM2r.
      rewrite ler_pM2r//.
      rewrite leNgt; apply/negP => mpn.
      have := @disjoint_contiguous_itvs _ Z.
      move/trivIsetP/(_ (h1 (OrderedBounds.idx A B m p)) (h1 n)) => /=.
      move/(_ I I pn)/eqP.
      apply/negP/set0P.
      exists ((A (OrderedBounds.idx A B m p) + B (OrderedBounds.idx A B m p)) / 2); split.
        rewrite contiguous_ooitv//= in_itv/=; rewrite !midf_lt//.
        apply: contiguous_itvs1_lt_contiguous_itvs2 => //.
        suff: supp (h1 (OrderedBounds.idx A B m p)) by [].
        have [+ _ _] := @bij _ _ _ _ h1.
        exact.
      rewrite contiguous_ooitv//= in_itv/=; apply/andP; split.
        rewrite -/(A n) (splitr (A n)) mulrDl ltrD//.
          rewrite ltr_pM2r//.
          move: xn.
          rewrite contiguous_ooitv//= in_itv/= => /andP[+ _].
          rewrite xamp /a_ OrderedBounds.anth.
          by have [-> _ _] := ListOfBounds.nth_abiE A B d pltm1; rewrite -OrderedBounds.idxE.
        by rewrite ltr_pM2r.
      rewrite -/(B n) (splitr (B n)) mulrDl.
      by apply: ltrD; rewrite ltr_pM2r.
    rewrite contiguous_ooitv//= in_itv/=; apply/andP; split.
      rewrite -/(A n) (splitr (A n)) mulrDl.
      apply: ltrD.
        rewrite ltr_pM2r//.
        move: xn.
        rewrite contiguous_ooitv//= in_itv/= => /andP[+ _].
        rewrite xamp /a_ OrderedBounds.anth.
        by have [-> _ _] := ListOfBounds.nth_abiE A B d pltm1; rewrite -OrderedBounds.idxE.
      by rewrite ltr_pM2r.
    rewrite -/(B n) [in ltRHS](splitr (B n)) mulrDl.
    rewrite ltrD2r.
    by rewrite ltr_pM2r.
  apply/negP/negPf.
  apply: before_find.
  by rewrite pE.
rewrite OrderedBounds.daE OrderedBounds.anth.
have [-> -> +] := ListOfBounds.nth_abiE A B d pltm1.
rewrite -OrderedBounds.idxE => idxltm1 Apx xBp.
have np : h1 n != h1 (OrderedBounds.idx A B m p).
  (* lt_le_trans pltm1 nm *)
  have [_ injh1 _] := @bij _ _ _ _ h1.
  apply/eqP; move/injh1; rewrite inE/= => /(_ I I).
  move/eqP.
  rewrite gtn_eqF//.
  by rewrite (ltn_leq_trans idxltm1)// ltnW.
have := @disjoint_contiguous_itvs _ Z.
move/trivIsetP/(_ (h1 n) (h1 (OrderedBounds.idx A B m p))).
move/(_ I I np).
apply/eqP/set0P; exists x; split => //.
by rewrite contiguous_ooitv//= in_itv/= Apx xBp.
Qed.

Lemma hullZ_abcd n : c < d -> compact Z -> Z !=set0 ->
  [set` Rhull Z] =
  \bigcup_(i < n.+1) `[c_ n i, d_ n i]%classic `|`
  \bigcup_(i < n) `]a_ n i, b_ n i[%classic.
Proof.
move=> cd cZ Z_nonempty.
have clZ : closed Z by apply: compact_closed.
rewrite -(contiguous_itvs_Rhull clZ).
pose h := h1^-1%FUN.
have h1h : {in supp, cancel h h1} by exact: funK.
apply/seteqP; split => [r|r].
- move=> [|].
  + move=> [i _ Zir].
    have [hin|hin] := boolP (i \in map h1 (iota 0 n)).
      right.
      have [[idx_ord idx_ord_inv] /= [idx_ordE can_ord_inv can_inv_ord]]
        := OrderedBounds.idx_bij A B n.
      rewrite -/OrderedBounds.idx in idx_ordE.
      have hi_lt : (h i < n)%N.
        move: hin.
        rewrite -{1}(h1h i).
         by rewrite inE; exists r.
       rewrite mem_map.
         move=> t0 t1.
         have [_ + _]:= @bij _ _ _ _ h1.
         by apply => //; rewrite inE.
       by rewrite mem_iota add0n => /andP[].
      exists (idx_ord_inv (Ordinal hi_lt)).
        by rewrite /=.
      rewrite /a_ OrderedBounds.anth /b_ OrderedBounds.bnth.
      have []// := @ListOfBounds.nth_abiE _ A B d n (idx_ord_inv (Ordinal hi_lt)).
      move=> -> ->; rewrite -OrderedBounds.idxE.
      rewrite -/OrderedBounds.idx.
      rewrite !idx_ordE.
      rewrite [X in (idx_ord X < _)%N](_ : _ = idx_ord_inv (Ordinal hi_lt)).
        exact: val_inj.
      rewrite [X in A (idx_ord X)] (_ : _ = idx_ord_inv (Ordinal hi_lt)).
        exact: val_inj.
      rewrite [X in B (idx_ord X)] (_ : _ = idx_ord_inv (Ordinal hi_lt)).
        exact: val_inj.
      rewrite can_inv_ord/=.
      move=> _.
      move: (Zir).
      rewrite (contiguous_ooitv ubZ lbZ).
      rewrite /A /B.
      rewrite !h1h//.
      by rewrite inE; exists r.
    left.
    have ih1hi : i = h1 (h i) by rewrite h1h// inE; exists r.
    have nhi : (n <= h i)%N.
      move: hin.
      rewrite {1}ih1hi mem_map.
        move=> x y.
        have/set_bij_inj := @bij _ _ _ _ h1.
        by apply; rewrite !inE.
      by rewrite mem_iota add0n leq0n/= -ltnNge ltnS.
    rewrite ih1hi in Zir.
    have [k kn2 rcd] := citvScd_tmp cZ Z_nonempty Zir nhi.
    by exists k.
  + move=> Zr.
    left.
    exact: Zcd.
- move=> [[i _]|[i _]]; rewrite (contiguous_itvs_Rhull clZ).
  + rewrite /= in_itv/= => /andP[cir rdi].
    rewrite compact_Rhull// in_itv/=; apply/andP; split.
      by rewrite (le_trans _ cir)// inf_le_c.
    by rewrite (le_trans rdi)// d_le_sup.
  + rewrite /= in_itv/= => /andP[/ltW air /ltW rbi].
    rewrite compact_Rhull// in_itv/=; apply/andP; split.
      by rewrite (le_trans _ air)// inf_le_a.
    by rewrite (le_trans rbi)// b_le_sup.
Qed.

Lemma disj_abcd n :
  \bigcup_(i < n.+1) `[c_ n i, d_ n i]%classic `&`
  \bigcup_(i < n) contiguous_itvs Z (h1 i) = set0.
Proof.
rewrite eqEsubset; split => x//=.
move=> [[i/= iltn2 xcidi] [j/= jltn1]].
rewrite contiguous_ooitv//= -/(A j) -/(B j).
have [[idx_ord idx_inv] /= [idx_ordE inv_ord ord_inv]] := OrderedBounds.idx_bij A B n.
rewrite -/OrderedBounds.idx in idx_ordE.
destruct n => //.
set j' : 'I_ n.+1 := Ordinal jltn1.
have -> : j = nat_of_ord j' by [].
rewrite -(ord_inv j').
rewrite (_ : idx_inv j' = Ordinal (ltn_ord (idx_inv j'))).
  exact/val_inj.
rewrite -idx_ordE.
rewrite (OrderedBounds.idxE A B d)//.
have [] := @ListOfBounds.nth_abiE _ A B d n.+1 (idx_inv j'); first by [].
move=> <- <- _.
rewrite -OrderedBounds.anth -OrderedBounds.bnth.
rewrite in_itv/= => /andP[aj'x bxj'].
move : xcidi.
rewrite OrderedBounds.cbE OrderedBounds.daE.
rewrite in_itv/=; apply/negP; rewrite negb_and -!ltNge; apply/orP.
case: i iltn2 => /=.
  move=> _; right.
  apply: le_lt_trans aj'x.
  by rewrite le_sorted_leq_nth// ?ListOfBounds.sorted_seq_a// inE size_tuple.
move=> i.
rewrite ltnS => iltn1.
have [ji|ij] := leqP (idx_inv j') i.
  left.
  rewrite (lt_le_trans bxj')//.
  by rewrite le_sorted_leq_nth ?(OrderedBounds.sorted_seq_b _ _ trivIsetAB)// inE size_tuple.
right.
apply: le_lt_trans aj'x.
move: iltn1.
rewrite leq_eqVlt => /predU1P[|].
  move/eq_add_S => eqin.
  rewrite -!/(a_ _ _) /a_ eqin OrderedBounds.a_default//.
  by rewrite OrderedBounds.a_default// -[ltnLHS]eqin.
rewrite ltnS => iltn.
by rewrite le_sorted_leq_nth// ?ListOfBounds.sorted_seq_a// inE size_tuple.
Qed.

Lemma dltc n i j : (j.-1 < n)%N -> (i < j)%N -> d_ n i < c_ n j.
Proof.
move=> nj ij.
rewrite OrderedBounds.daE OrderedBounds.cbE.
case: ifPn => [/eqP j0|j0]; first by rewrite j0 in ij.
have ni : (i < n)%N.
  rewrite (leq_trans ij)//.
  move: nj.
  by rewrite prednK// lt0n.
apply: (@lt_le_trans _ _ (b_ n i)).
  exact: OrderedBounds.a_lt_b.
apply/sorted_leq_nth => //.
- exact: le_trans.
- by apply: OrderedBounds.sorted_seq_b => //; exact: trivIsetAB.
- by rewrite inE !size_tuple.
- by rewrite inE !size_tuple.
- by rewrite -ltnS prednK// lt0n.
Qed.

Lemma disj_cd n :
  trivIset [set: nat] (fun i1 : nat => `]A i1, B i1[%classic) ->
  trivIset (`I_ n.+1) (fun i => `[c_ n i, d_ n i]%classic).
Proof.
move=> trAB.
apply/trivIsetP => i j /= in1 jn1 ij.
wlog : i j in1 jn1 ij / (i < j)%N.
  move=> wlg.
  move: ij; rewrite neq_lt => /orP[|] ij.
    by rewrite wlg// lt_eqF.
  by rewrite setIC wlg// lt_eqF.
move=> {}ij.
rewrite !OrderedBounds.cbE !OrderedBounds.daE.
case: ifPn => [/eqP ->|i0].
  rewrite ifF.
    by contra: ij => ->.
  rewrite -subset0 => x [/=] /[!in_itv]/= /andP[cx xai] /andP[j1x xaj].
  have : b_ n j.-1 <= a_ n 0.
    by rewrite (le_trans _ xai).
  apply/negP; rewrite -ltNge.
  rewrite (@le_lt_trans _ _ (a_ n j.-1))//.
    apply/sorted_leq_nth => //.
    exact: le_trans.
    exact: ListOfBounds.sorted_seq_a.
    by rewrite inE !size_tuple (@ltn_leq_trans j)// (leq_ltn_trans _ ij).
    by rewrite inE !size_tuple prednK// (leq_ltn_trans _ ij).
  apply: OrderedBounds.a_lt_b => //.
  by rewrite prednK// (leq_ltn_trans _ ij).
rewrite ifF.
  contra: i0 => j0.
  by move: ij; rewrite j0.
rewrite -subset0 => x [/=] /[!in_itv]/= /andP[bi1x xai] /andP[j1x xaj].
have : b_ n j.-1 <= a_ n i by rewrite (le_trans _ xai).
apply/negP; rewrite -ltNge.
rewrite (@lt_le_trans _ _ (b_ n i))//.
  apply: OrderedBounds.a_lt_b => //.
  by rewrite (ltn_leq_trans ij).
apply/sorted_leq_nth => //.
- exact: le_trans.
- exact: OrderedBounds.sorted_seq_b.
- by rewrite inE !size_tuple (ltn_leq_trans ij).
- by rewrite inE !size_tuple prednK// (leq_ltn_trans _ ij).
- by rewrite -ltnS prednK// (leq_ltn_trans _ ij).
Qed.

Lemma citvScd k : compact Z -> Z !=set0 ->
  forall n, (n <= k)%N ->
  exists p, (p < n.+1)%N /\
    `]A k, B k[%classic `<=` `[c_ n p, d_ n p].
Proof.
move=> cZ Z_nonempty n nk.
have [x kx] : contiguous_itvs Z (h1 k) !=set0.
  by have[+ _ _] := @bij _ _ _ _ h1; apply.
have [i in1 cdix/=] := citvScd_tmp cZ Z_nonempty kx nk.
exists i; split => //.
(* lemma *)
move=> z /[dup] ABkz.
rewrite /A /B -contiguous_ooitv// => kz.
have [j jn2 cdjz/=] := citvScd_tmp cZ Z_nonempty kz nk.
rewrite -/(c_ _ _) -/(d_ _ _) in cdjz.
suff -> : i = j :> nat by [].
apply/not_notP => /eqP ij.
have [|zx] := leP x z.
  move=> xz.
  have {}ij : (i < j)%N.
    rewrite ltnNge; apply/negP => ji.
    have djci : d_ n j <= c_ n i.
      rewrite OrderedBounds.cbE OrderedBounds.daE.
      have [i0|i0] := eqVneq i 0.
        subst i.
        rewrite leqn0 in ji.
        by rewrite (eqP ji) eqxx in ij.
          (* rewrite [in leRHS]ifF.
            by apply/negbTE. *)
      rewrite /OrderedBounds.a_ /OrderedBounds.b_ -/seq_b.
      apply: (@le_trans _ _ (b_ n j)).
        exact: OrderedBounds.a_le_b.
      rewrite /OrderedBounds.b_.
      rewrite leq_eqVlt eq_sym (negPf ij) /= in ji.
      apply/sorted_leq_nth => //.
      - exact: le_trans.
      - by rewrite OrderedBounds.sorted_seq_b => //; exact: trivIsetAB.
      - by rewrite inE size_tuple (leq_trans ji)// -ltnS.
      - by rewrite inE size_tuple prednK// ?lt0n// -ltnS.
      - rewrite -subn1 leq_subCr ?lt0n// 1?ltnW//.
        by rewrite subn_eq0 -ltnNge.
    have cidj : c_ n i <= d_ n j.
      move: cdix cdjz; rewrite !in_itv/= => /andP[cix xdi] /andP[cjz zdj].
      by rewrite (le_trans cix)// (le_trans xz)//.
    have /eqP : d_ n j = c_ n i.
      by apply/eqP; rewrite eq_le djci cidj.
    rewrite lt_eqF//.
    apply: dltc => //.
      rewrite -subn1.
      rewrite ltn_psubLR//.
      destruct n => //.
      rewrite ltnS leqn0 in jn2.
      rewrite ltnS in in1.
      rewrite leqn0 in in1.
      by rewrite (eqP in1) (eqP jn2) eqxx in ij.
    by rewrite ltn_neqAle eq_sym ij ji.
  have [l ilj [H1 H2]] : exists2 l, (i <= l < j)%N & (d_ n i <= a_ n l <= b_ n l /\ b_ n l <= c_ n j).
    exists i; first by rewrite leqnn ij.
    split.
      rewrite OrderedBounds.daE lexx/=.
      exact: OrderedBounds.a_le_b => // i0.
    rewrite OrderedBounds.cbE ifF.
      by apply/negbTE; rewrite -lt0n (leq_trans _ ij).
    apply/sorted_leq_nth => //.
    - exact: le_trans.
    - by apply: OrderedBounds.sorted_seq_b => //; exact: trivIsetAB.
    - by rewrite !inE !size_tuple (ltn_leq_trans ij).
    - by rewrite !inE !size_tuple prednK// (leq_ltn_trans _ ij).
    - rewrite -ltnS prednK//.
      by rewrite (leq_ltn_trans _ ij).
  have xzk : `[x, z]%classic `<=` contiguous_itvs Z (h1 k).
    move=> t/= txz.
    have := @is_interval_contiguous_itvs _ Z (h1 k) _ _ kx kz t.
    by rewrite !(itvP txz) => /(_ isT).
  have : `]a_ n l, b_ n l[ `<` contiguous_itvs Z (h1 k).
    apply: (proper_subset_trans _ xzk).
    apply/proper_itvoo_cc.
      rewrite OrderedBounds.a_lt_b//.
      by move/andP : ilj => [_ /ltn_leq_trans]; apply; rewrite -ltnS.
    split.
      rewrite (@le_trans _ _ (d_ n i)); last by move/andP : H1 => [].
        by rewrite (itvP cdix).
      by move/andP : H1 => [].
    rewrite (@le_trans _ _ (c_ n j)); last by move/andP : H1 => [].
      by [].
    by rewrite (itvP cdjz).
  rewrite /a_ OrderedBounds.anth.
  rewrite /b_ OrderedBounds.bnth.
  have ln : (l < n)%N.
    move : ilj => /andP[_ /ltn_leq_trans]; apply.
    by rewrite -ltnS.
  have [-> -> ?] := ListOfBounds.nth_abiE A B d ln.
  rewrite /A /B/=.
  rewrite -contiguous_ooitv//.
  apply: contiguous_itvs_not_nested.
  by have [+ _ _] := @bij _ _ _ _ h1; exact.
have {}ij : (j < i)%N.
  rewrite ltnNge; apply/negP => ji.
  have dicj : d_ n i <= c_ n j.
    rewrite OrderedBounds.cbE OrderedBounds.daE.
    have [j0|j0] := eqVneq j 0.
      subst j.
      rewrite leqn0 in ji.
      by rewrite (eqP ji) eqxx in ij.
    apply: (@le_trans _ _ (a_ n j.-1)); last exact: OrderedBounds.a_le_b.
    rewrite -/a_.
    rewrite leq_eqVlt (negbTE ij)/= in ji.
    apply/sorted_leq_nth => //.
    - exact: le_trans.
    - exact: ListOfBounds.sorted_seq_a.
    - rewrite inE (ltn_leq_trans ji)// size_tuple.
      by rewrite ?lt0n// -ltnS.
    - by rewrite inE -ltnS prednK// ?lt0n// size_tuple.
    by rewrite -ltnS prednK ?lt0n.
  have cjdi : c_ n j <= d_ n i.
    move: cdix cdjz; rewrite !in_itv/= => /andP[cix xdi] /andP[cjz zdj].
    by rewrite (le_trans cjz)// (le_trans (ltW zx)).
  have /eqP : d_ n i = c_ n j.
    by apply/eqP; rewrite eq_le cjdi dicj.
  rewrite lt_eqF//.
  apply: dltc => //.
    rewrite -subn1.
    rewrite ltn_psubLR//.
    destruct n => //.
    rewrite ltnS leqn0 in jn2.
    rewrite ltnS in in1.
    rewrite leqn0 in in1.
    by rewrite (eqP in1) (eqP jn2) eqxx in ij.
  by rewrite ltn_neqAle ij ji.
have [l ilj [H1 H2]] : exists2 l, (j <= l < i)%N & (d_ n j <= a_ n l <= b_ n l /\ b_ n l <= c_ n i).
  exists j; first by rewrite leqnn ij.
  split.
    by rewrite OrderedBounds.daE lexx/= OrderedBounds.a_le_b.
  rewrite OrderedBounds.cbE ifF.
    by apply/negbTE; rewrite -lt0n (leq_trans _ ij).
  apply/sorted_leq_nth => //.
  - exact: le_trans.
  - by apply: OrderedBounds.sorted_seq_b => //; exact: trivIsetAB.
  - by rewrite !inE !size_tuple (ltn_leq_trans ij)// -ltnS.
  - by rewrite !inE !size_tuple prednK// ?(leq_ltn_trans _ ij)// -ltnS.
  - by rewrite -ltnS prednK// (leq_ltn_trans _ ij).
have xzk : `[z, x]%classic `<=` contiguous_itvs Z (h1 k).
  move=> t/= txz.
  have := @is_interval_contiguous_itvs _ Z (h1 k) _ _ kz kx t.
  by rewrite !(itvP txz) => /(_ isT).
have : `]a_ n l, b_ n l[ `<` contiguous_itvs Z (h1 k).
  apply: (proper_subset_trans _ xzk).
  apply/proper_itvoo_cc.
    apply: OrderedBounds.a_lt_b; first by move=> ?; exact: A_lt_B.
    by move/andP : ilj => [_ /ltn_leq_trans]; apply; rewrite -ltnS.
  split.
    rewrite (@le_trans _ _ (d_ n j)); last by move/andP : H1 => [].
      by rewrite (itvP cdjz).
    by move/andP : H1 => [].
  rewrite (@le_trans _ _ (c_ n i)); last by move/andP : H1 => [].
    by [].
  by rewrite (itvP cdix).
rewrite /a_ OrderedBounds.anth.
rewrite /b_ OrderedBounds.bnth.
have ln : (l < n)%N.
  move : ilj => /andP[_ /ltn_leq_trans]; apply.
  by rewrite -ltnS.
have [-> -> ?] := ListOfBounds.nth_abiE A B d ln.
rewrite -contiguous_ooitv//.
apply: contiguous_itvs_not_nested.
by have [+ _ _] := @bij _ _ _ _ h1; exact.
Qed.

(* TODO: weaken hypothesis, without (perfect_set Z)? *)
Lemma cltd n i : Z !=set0 -> perfect_set Z ->
  (i < n.+1)%N -> c_ n i < d_ n i.
Proof.
move=> Z0 /[dup]pZ /perfectP[cZ iZ0] iltn1.
have compactZ : compact Z by rewrite Rcompact_boundE.
have Zc : Z c by rewrite ((closure_id _).1 cZ); exact: closure_inf.
have Zd : Z d by rewrite ((closure_id _).1 cZ); exact: closure_sup.
have citvE p q : (q < p)%N ->
  contiguous_itvs Z (h1 (OrderedBounds.idx A B p q)) = `]a_ p q, b_ p q[%classic.
  rewrite contiguous_ooitv// (OrderedBounds.idxE A B d p q) -/(A _) -/(B _) => pq.
  by have [<- <- _] := ListOfBounds.nth_abiE A B d pq; rewrite -OrderedBounds.anth -OrderedBounds.bnth.
rewrite lt_neqAle c_le_d// andbT.
have inf_lt_sup : c < d.
  apply: has_bound_not_subset1_inf_sup => //; move/is_subset1P => [|[x Z1]].
    exact/eqP/set0P.
  by move: iZ0; rewrite Z1 is_subset1_isolated; apply/eqP/set0P; exists x.
rewrite OrderedBounds.cbE OrderedBounds.daE; case: i iltn1 => //=[|i].
  case: n => //[_|n _].
    by rewrite OrderedBounds.a_default// lt_eqF.
  apply/negP => /eqP inf_eq_a.
  move/eqP : iZ0; apply/negP/set0P; exists c; split; rewrite ?inE//.
  exists `]c - 1, b_ n.+1 0[%classic => //.
    rewrite nbhsE/=; exists `]c - 1, b_ n.+1 0[%classic => //; split => //=.
    by rewrite in_itv/= inf_eq_a OrderedBounds.a_lt_b// gtrBl andbT.
  rewrite eqEsubset; split.
    move=> x/=[+ Zx]; rewrite in_itv/= => /andP[c1x xb0].
    apply/eqP; rewrite eq_le leNgt.
    have/sub_Rhull := Zx; rewrite compact_Rhull//= in_itv/= => /andP[-> _].
    rewrite andbT; apply/negP => cx; move: Zx.
    apply: (@contiguous_itvs_subsetC _ _ (h1 (OrderedBounds.idx A B n.+1 0))).
    by rewrite citvE//= in_itv/= /a_ -inf_eq_a cx xb0.
  by rewrite sub1set inE/= in_itv/= gtrBl /b_ {1}inf_eq_a OrderedBounds.a_lt_b ?andbT.
rewrite ltnS leq_eqVlt => /predU1P[i1n|i1n].
  rewrite i1n OrderedBounds.a_default//.
  apply/negP => /eqP b_eq_sup; move/eqP: iZ0; apply/negP/set0P.
  exists d; split; rewrite ?inE//; exists `]a_ n i, d + 1[%classic => //.
    rewrite nbhsE/=; exists `]a_ n i, d + 1[%classic => //; split => //=.
    by rewrite in_itv/= ltrDl -b_eq_sup OrderedBounds.a_lt_b ?i1n/=.
  rewrite eqEsubset; split.
    move=> x/=[+ Zx]; rewrite in_itv/= => /andP[aix xd1].
    apply/eqP; rewrite eq_le; have/sub_Rhull := Zx; rewrite compact_Rhull//=.
    rewrite in_itv/= (leNgt d) => /andP[_ ->]; apply/negP => xd; have := Zx.
    apply: (@contiguous_itvs_subsetC _ _ (h1 (OrderedBounds.idx A B n i))).
    by rewrite citvE -i1n//= in_itv/= i1n /b_ b_eq_sup aix xd.
  by rewrite sub1set inE/= in_itv/= ltrDl /a_ -{2}b_eq_sup OrderedBounds.a_lt_b ?i1n/=.
apply/negP => /eqP b_eq_a.
move/eqP: iZ0; apply/negP/set0P; exists (a_ n i.+1); split.
  rewrite /a_ OrderedBounds.anth; have [-> _ _] := ListOfBounds.nth_abiE A B d i1n; rewrite inE.
  by apply: mem_contiguous_itvs1; have [+ _ _] := @bij _ _ _ _ h1; exact.
exists `]a_ n i, b_ n i.+1[%classic => //.
  rewrite nbhsE/=; exists `]a_ n i, b_ n i.+1[%classic => //; split => //=.
  by rewrite in_itv/= /a_  -{1}b_eq_a !OrderedBounds.a_lt_b// ltnW.
rewrite eqEsubset; split=> [x [/= + Zx]|].
  rewrite in_itv/= => /andP[aix xbi1].
  apply/eqP; rewrite eq_le -(negbK (_ && _)) negb_and -!ltNge; apply/negP.
  move=> /orP[ai1x|].
    move: Zx; apply: cplt_hull_complement.
    apply: (@contiguous_itvsS _ _ (h1 (OrderedBounds.idx A B n i.+1))).
    by rewrite citvE//= in_itv/= ai1x xbi1.
  rewrite /a_ -b_eq_a => xbi; move: Zx.
  apply: cplt_hull_complement.
  apply: (@contiguous_itvsS _ _ (h1 (OrderedBounds.idx A B n i))).
  by rewrite citvE//= ?in_itv/= ?aix ?xbi// ltnW.
rewrite sub1set inE/= in_itv/= /a_ -b_eq_a OrderedBounds.a_lt_b ?b_eq_a ?OrderedBounds.a_lt_b//= ?(ltnW i1n)//.
split => //; rewrite /a_ OrderedBounds.anth; have [-> _ _] := ListOfBounds.nth_abiE A B d i1n.
by apply: mem_contiguous_itvs1; have [+ _ _] := @bij _ _ _ _ h1; exact.
Qed.

End contiguous_itvs.
End ContItvs.
