From mathcomp Require Import boot order interval interval_inference ssralg.
From mathcomp Require Import ssrnum ssrint archimedean perm.
From mathcomp Require Import boolp classical_sets set_interval contra reals.
From mathcomp Require Import bz_mathcomp_extra.

(**md**************************************************************************)
(* # Lemmas to deal with ordering of sequences of interval bounds             *)
(*                                                                            *)
(* Given two sequences `A` and `B` of left and right bounds representing a    *)
(* sequence of intervals, this file provides two sequences `a_` and `b_`      *)
(* ordered w.r.t. left bounds. The sorting permutation is `perm_idx` and is   *)
(* such that `A perm_idx = a_`.                                               *)
(*                                                                            *)
(* `SeqOfItvs.perm_idx`                                                       *)
(* : the sorting permutation                                                  *)
(*                                                                            *)
(* `SeqOfItvs.a_ A def n`                                                     *)
(* : ordered sequence of left bounds (up to n)                                *)
(*                                                                            *)
(* `SeqOfItvs.b_ A B def n`                                                   *)
(* : the sequence of right bounds corresponding to `a_`                       *)
(*                                                                            *)
(* `SeqOfItvs.list_a/list_b`                                                  *)
(* : ordered lists of left/right bounds                                       *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Def Num.Theory.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma setD_bigcup_itvoo {R : realType} (A B : R^nat) (c d : R) n :
  (forall i, (i < n.+1)%N -> A i \in `[c, d]) ->
  (forall i, (i < n.+1)%N -> B i \in `[c, d]) ->
  sorted <=%R [seq A i | i <- iota 0 n.+1] ->
  sorted <=%R [seq B i | i <- iota 0 n.+1] ->
  (forall i, (i < n)%N -> B i <= A i.+1) ->
  `[c, d] `\` \big[setU/set0]_(i < n.+1) `]A i, B i[%classic =
  `[c, A 0]  `|`
  \big[setU/set0]_(i < n) `[B i, A i.+1]%classic `|`
  `[B n, d].
Proof.
elim: n c d A B => [c d A B acd bcd sorteda sortedb blea|].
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
move=> n ih c d A B acd bcd sorteda sortedb blea.
rewrite big_ord_recr/=.
rewrite setDE.
rewrite setCU.
rewrite setIA.
rewrite setIAC.
rewrite (_ : `[c, d] `&` _ = `[c, A n.+1] `|` `[B n.+1, d]).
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
  rewrite -(addn1 n.+1) iotaD.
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
rewrite -[X in X `<=` _](bigcup_mkord _ (fun i => `]A i, B i[%classic)).
move=> r [i ni/= rab].
rewrite in_itv/=.
apply/negP; rewrite negb_and; apply/orP; left.
rewrite -ltNge.
rewrite (@lt_le_trans _ _ (B i))//.
  by rewrite (itvP rab).
have := sorted_leq_nth le_trans lexx 0 sortedb i n.+1.
rewrite !inE !size_map size_iota.
move=> /(_ (ltnW ni) ltac:(by []) (ltnW ni)).
rewrite !(nth_map 0) ?size_iota//; first exact: ltnW.
by rewrite !nth_iota//; last exact: ltnW.
Qed.

Definition ordered_itvs {R : realType} n (A B : R^nat) :=
  forall i j : 'I_n, (i < j)%N -> B i <= A j.

Module SeqOfItvs.
Section sorting_permutation.
Context {R : realType} (A : R^nat).

(* indices of 'I_n, sorted by increasing left bound *)
Definition list_idx n : seq 'I_n :=
  sort (fun i j : 'I_n => A i <= A j) (enum 'I_n).

Lemma size_list_idx n : size (list_idx n) = n.
Proof. by rewrite /list_idx size_sort size_enum_ord. Qed.

Lemma uniq_list_idx n : uniq (list_idx n).
Proof. by rewrite /list_idx sort_uniq enum_uniq. Qed.

Lemma perm_list_idx n : perm_eq (list_idx n) (enum 'I_n).
Proof. by rewrite /list_idx perm_sort perm_refl. Qed.

Lemma sorted_list_idx n : sorted <=%R [seq A (nat_of_ord i) | i <- list_idx n].
Proof.
by rewrite sorted_map /list_idx sort_sorted// => i j; exact: le_total.
Qed.

Definition tuple_idx n : n.-tuple 'I_n := Tuple (introT eqP (size_list_idx n)).

Lemma tuple_idx_inj n : injective (tnth (tuple_idx n)).
Proof. apply/tuple_uniqP; exact: uniq_list_idx. Qed.

Definition perm_idx n : {perm 'I_n} := perm (@tuple_idx_inj n).

Lemma nth_list_perm_idx n x0 (i : 'I_n) : nth x0 (list_idx n) i = perm_idx n i.
Proof. by rewrite /perm_idx permE (tnth_nth x0). Qed.

Lemma nth_map_list_perm_idx n T (x0 : T) (f : nat -> T) (i : 'I_n) :
  nth x0 [seq f (nat_of_ord k) | k <- list_idx n] i = f (perm_idx n i).
Proof. by rewrite (nth_map i) ?size_list_idx ?ltn_ord// nth_list_perm_idx. Qed.

Lemma perm_idx_sorted n (i j : 'I_n) : (i <= j)%N ->
  A (perm_idx n i) <= A (perm_idx n j).
Proof.
move=> ij.
rewrite -(nth_map_list_perm_idx (0 : R) A i) -(nth_map_list_perm_idx (0 : R) A j).
by rewrite le_sorted_leq_nth ?inE ?size_map ?size_list_idx ?ltn_ord//
  sorted_list_idx.
Qed.

End sorting_permutation.

Section interval_bounds.
Context {R : realType} (A B : R^nat).

Definition a_ def n i : R :=
  if insub i is Some j then A (perm_idx A n j) else def.
Arguments a_ : simpl never.

Definition b_ def n i : R :=
  if insub i is Some j then B (perm_idx A n j) else def.
Arguments b_ : simpl never.

Lemma Aperm def n i (ni : (i < n)%N) :
  A (perm_idx A n (Ordinal ni)) = a_ def n i.
Proof. by rewrite /a_ insubT. Qed.

Lemma Bperm def n i (ni : (i < n)%N) :
  B (perm_idx A n (Ordinal ni)) = b_ def n i.
Proof. by rewrite /b_ insubT. Qed.

Lemma Aperm_ord def n (i : 'I_n) : A (perm_idx A n i) = a_ def n i.
Proof. by rewrite /a_ valK. Qed.

Lemma Bperm_ord def n (i : 'I_n) : B (perm_idx A n i) = b_ def n i.
Proof. by rewrite /b_ valK. Qed.

Lemma ordered_itvs n (AB : forall i, (i < n)%N -> A i < B i)
    (tAB : trivIset `I_n (fun i => `]A i, B i[%classic)):
  ordered_itvs n (a_ 0 n) (b_ 0 n).
Proof.
move=> i j ij; rewrite -Aperm_ord -Bperm_ord.
have Apq := perm_idx_sorted A (ltnW ij).
have pq : (perm_idx A n i != perm_idx A n j :> nat).
  by apply/eqP => /val_inj/perm_inj eij; move: ij; rewrite eij ltnn.
move/trivIsetP : tAB.
move=> /(_ _ _ (ltn_ord (perm_idx A n i)) (ltn_ord (perm_idx A n j)) pq).
have := AB _ (ltn_ord (perm_idx A n i)); have := AB _ (ltn_ord (perm_idx A n j)).
move: pq Apq; move: (nat_of_ord (perm_idx A n i)) (nat_of_ord (perm_idx A n j)).
move=> p q _ Apq ABq ABp disj.
rewrite leNgt; apply/negP => BA; move: disj.
have Am : A q < minr (B p) (B q) by rewrite lt_min BA ABq.
rewrite -subset0 => /(_ ((A q + minr (B p) (B q)) / 2))[].
split; rewrite /= in_itv/=; apply/andP; split.
- by rewrite (le_lt_trans Apq)// (midf_lt Am).1.
- by rewrite (lt_le_trans (midf_lt Am).2)// ge_min lexx.
- exact: (midf_lt Am).1.
- by rewrite (lt_le_trans (midf_lt Am).2)// ge_min lexx orbT.
Qed.

Lemma a_default def m n : (m >= n)%N -> a_ def n m = def.
Proof. by rewrite /a_; case: insubP => [j _ <-|//]; rewrite leqNgt ltn_ord. Qed.

Lemma b_default def m n : (m >= n)%N -> b_ def n m = def.
Proof. by rewrite /b_; case: insubP => [j _ <-|//]; rewrite leqNgt ltn_ord. Qed.

Definition list_a n := [seq A (nat_of_ord i) | i <- list_idx A n].
Definition list_b n := [seq B (nat_of_ord i) | i <- list_idx A n].

Lemma size_list_a n : size (list_a n) = n.
Proof. by rewrite /list_a size_map size_list_idx. Qed.

Lemma size_list_b n : size (list_b n) = n.
Proof. by rewrite /list_b size_map size_list_idx. Qed.

Lemma nth_list_a def n i : nth def (list_a n) i = a_ def n i.
Proof.
have [ni|ni] := ltnP i n; last first.
  by rewrite a_default// nth_default// size_list_a.
by rewrite /list_a -[i]/(nat_of_ord (Ordinal ni)) nth_map_list_perm_idx
  -Aperm_ord.
Qed.

Lemma nth_list_b def n i : nth def (list_b n) i = b_ def n i.
Proof.
have [ni|ni] := ltnP i n; last first.
  by rewrite b_default// nth_default// size_list_b.
by rewrite /list_b -[i]/(nat_of_ord (Ordinal ni)) nth_map_list_perm_idx
  -Bperm_ord.
Qed.

Let sorted_list_a n : sorted <=%R (list_a n).
Proof. exact: sorted_list_idx. Qed.

Lemma a_nondecreasing def n i j : (i < n)%N -> (j < n)%N -> (i <= j)%N ->
  a_ def n i <= a_ def n j.
Proof.
move=> ni nj ij.
by rewrite -!nth_list_a le_sorted_leq_nth ?inE ?size_list_a// sorted_list_a.
Qed.

Lemma a_lt_b def n i : (forall i, (i < n)%N -> A i < B i) ->
  (i < n)%N -> a_ def n i < b_ def n i.
Proof.
move=> AB ni.
rewrite -[i]/(nat_of_ord (Ordinal ni)) -Aperm_ord -Bperm_ord; exact: AB.
Qed.

Lemma a_le_b def n i : (forall i, (i < n)%N -> A i < B i) ->
  a_ def n i <= b_ def n i.
Proof.
move=> AB.
have [ni|ni] := leqP n i; first by rewrite a_default// b_default.
exact/ltW/a_lt_b.
Qed.

Lemma trivIset_AB_trivIset_ab def n :
  trivIset `I_n (fun i => `]A i, B i[%classic) ->
  trivIset `I_n (fun i => `]a_ def n i, b_ def n i[%classic).
Proof.
move=> /trivIsetP trAB; apply/trivIsetP => /= i j ni nj ij.
rewrite -[i]/(nat_of_ord (Ordinal ni)) -[j]/(nat_of_ord (Ordinal nj)).
rewrite -!Aperm_ord -!Bperm_ord; apply: trAB => //=.
apply/eqP => /val_inj/perm_inj/(congr1 (@nat_of_ord n))/= eij.
by move/eqP: ij.
Qed.

Let a_nondecreasing_b_nondecreasing def n i j : (i < n)%N -> (j < n)%N ->
  (forall i, (i < n)%N -> A i < B i) ->
  trivIset `I_n (fun i => `]A i, B i[%classic) ->
  a_ def n i <= a_ def n j ->
  b_ def n i <= b_ def n j.
Proof.
move=> ni nj /(@a_lt_b def n) a_b_ trab Ha_.
have [->//|ij] := eqVneq i j.
have H2 := a_b_ j nj.
rewrite leNgt; apply/negP => abs.
have /trivIsetP/(_ i j ni nj ij) := @trivIset_AB_trivIset_ab def n trab.
pose x := (a_ def n j + b_ def n j) / 2.
rewrite -subset0 => /(_ x)[].
split.
  rewrite /= in_itv/= /x.
  apply/andP; split.
    by rewrite (le_lt_trans Ha_)// midf_lt.
  by rewrite (le_lt_trans _ abs)// midf_le// ltW.
by rewrite /= in_itv/= /x !midf_lt.
Qed.

Let sorted_list_b n : (forall i, (i < n)%N -> A i < B i) ->
  trivIset `I_n (fun i => `]A i, B i[%classic) ->
  sorted <=%R (list_b n).
Proof.
move=> AB trAB; apply/(sortedP 0) => i; rewrite size_list_b => i1n.
have ni : (i < n)%N := ltnW i1n.
rewrite !nth_list_b.
apply: (@a_nondecreasing_b_nondecreasing 0 n i i.+1 ni i1n AB trAB).
exact: (a_nondecreasing 0 ni i1n (leqnSn i)).
Qed.

Lemma b_nondecreasing def n i j : (forall i, (i < n)%N -> A i < B i) ->
  trivIset `I_n (fun i => `]A i, B i[%classic) ->
  (i < n)%N -> (j < n)%N -> (i <= j)%N ->
  b_ def n i <= b_ def n j.
Proof.
move=> AB trAB ni nj ij.
by rewrite -!nth_list_b le_sorted_leq_nth ?inE ?size_list_b// sorted_list_b.
Qed.

Lemma inf_le_a def c : c <= def ->
  (forall i, c <= A i) ->
  (forall n i, c <= a_ def n i).
Proof.
move=> cdef cA_ n i.
have [ni|ni] := leqP n i; first by rewrite a_default.
by rewrite -[i]/(nat_of_ord (Ordinal ni)) -Aperm_ord; exact: cA_.
Qed.

Lemma b_le_sup def d : def <= d ->
  (forall i, B i <= d) ->
  (forall n i, b_ def n i <= d).
Proof.
move=> ddef B_d n i.
have [ni|ni] := leqP n i; first by rewrite b_default.
by rewrite -[i]/(nat_of_ord (Ordinal ni)) -Bperm_ord; exact: B_d.
Qed.

Lemma b_le_a d n : (forall i, (i < n)%N -> A i < B i) ->
  trivIset `I_n (fun i => `]A i, B i[%classic) ->
  (forall i, B i <= d) ->
  forall i, b_ d n i <= a_ d n i.+1.
Proof.
move=> AB trAB B_d i.
have [ni1|i1n] := leqP n i.+1.
  by rewrite a_default//; exact: b_le_sup.
have ni : (i < n)%N := ltnW i1n.
have ai := a_nondecreasing d ni i1n (leqnSn i).
have bi := b_nondecreasing d AB trAB ni i1n (leqnSn i).
rewrite leNgt; apply/negP => abi.
have := @trivIset_AB_trivIset_ab d n trAB.
move=> /trivIsetP/(_ i i.+1 ni i1n (negbT (ltn_eqF (ltnSn i)))).
rewrite -subset0 => /(_ ((a_ d n i.+1 + b_ d n i) / 2))[].
split.
  rewrite /= in_itv/=; apply/andP; split.
    by rewrite (le_lt_trans ai)// midf_lt.
  by rewrite midf_lt.
rewrite /= in_itv/=; apply/andP; split; first by rewrite midf_lt.
by rewrite (lt_le_trans _ bi)// midf_lt.
Qed.

Let list_cd c d n := zip (c :: list_b n) (rcons (list_a n) d).

Definition list_c c d n := unzip1 (list_cd c d n).

Definition list_d c d n := unzip2 (list_cd c d n).

Lemma size_list_d c d n : size (list_d c d n) = n.+1.
Proof.
by rewrite /list_d size_map size_zip size_rcons/= size_list_a size_list_b minnn.
Qed.

Definition c_ c d n j := nth d (list_c c d n) j.

Lemma cbE c d n j : c_ c d n j = if j == 0 then c else b_ d n j.-1.
Proof.
have H : (size (c :: list_b n) <= size (rcons (list_a n) d))%N.
  by rewrite size_rcons size_list_a /= size_list_b.
rewrite /c_ /list_c /list_cd (unzip1_zip H).
by case: j => [//|j]; rewrite /= nth_list_b.
Qed.

Definition d_ c d n j := nth d (list_d c d n) j.

Lemma daE c d n j : d_ c d n j = a_ d n j.
Proof.
have H : (size (rcons (list_a n) d) <= size (c :: list_b n))%N.
  by rewrite size_rcons size_list_a /= size_list_b.
rewrite /d_ /list_d /list_cd (unzip2_zip H) nth_rcons size_list_a.
case: (ltnP j n) => [jn|nj]; first exact: nth_list_a.
by rewrite /= if_same a_default.
Qed.

Lemma trivIset_cd c d :
  let c_ := c_ c d in
  let d_ := d_ c d in
  forall n, (forall i, (i < n)%N -> A i < B i) ->
    trivIset [set: 'I_n.+1] (fun i => `[c_ n i, d_ n i]%classic).
Proof.
move=> c_ d_ n AB.
move=> i j _ _ [x/= [xi xj]]/=.
apply/eqP/not_notP => /negP => ij.
wlog : i j x xi xj ij / (i < j)%N.
  move=> H.
  move: (ij); rewrite neq_ltn => /orP[iltj|jlti].
    exact: (H i j x).
  by apply: (H j i x) => //; rewrite eq_sym.
move=> {}ij.
move: xi xj.
rewrite !in_itv/= => /andP[_ +] /andP[+ _].
move/[swap]/le_trans => H /H {H}.
apply/negP; rewrite -ltNge.
rewrite /d_ daE /c_ cbE.
have [j0|j0] := eqVneq (j : nat) O.
  by rewrite j0 in ij.
case: j ij j0 => -[//|j/= /[!ltnS] jn ij _].
apply: (@le_lt_trans _ _ (a_ d n j)).
  by rewrite a_nondecreasing// (leq_ltn_trans ij).
by rewrite -Aperm// -Bperm AB.
Qed.

Lemma d_lt_c c d n i j : (forall i, (i < n)%N -> A i < B i) ->
  trivIset `I_n (fun i => `]A i, B i[%classic) ->
  (j.-1 < n)%N -> (i < j)%N -> d_ c d n i < c_ c d n j.
Proof.
move=> A_lt_B tAB nj ij.
rewrite daE cbE.
case: ifPn => [/eqP j0|j0]; first by rewrite j0 in ij.
have ni : (i < n)%N.
  rewrite (leq_trans ij)//.
  move: nj.
  by rewrite prednK// lt0n.
apply: (@lt_le_trans _ _ (b_ d n i)).
  exact: a_lt_b.
rewrite -/b_ b_nondecreasing//.
by rewrite -ltnS prednK// lt0n.
Qed.

End interval_bounds.
End SeqOfItvs.

Arguments SeqOfItvs.Aperm {R A} def {n} i.
Arguments SeqOfItvs.Bperm {R A B} def {n} i.
