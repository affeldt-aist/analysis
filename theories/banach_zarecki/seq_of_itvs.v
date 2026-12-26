From HB Require Import structures.
From Stdlib Require Import Bool.
From mathcomp Require Import boot order interval_inference ssralg ssrnum.
From mathcomp Require Import ssrint interval archimedean perm finmap.
#[warning="-warn-library-file-internal-analysis"]
From mathcomp Require Import unstable.
From mathcomp Require Import boolp classical_sets functions contra cardinality.
From mathcomp Require Import reals topology normedtype ereal sequences derive.
From mathcomp Require Import measure lebesgue_measure numfun realfun.
From mathcomp Require Import measurable_realfun.
From mathcomp Require Import bz_mathcomp_extra bz_analysis_extra.

(**md**************************************************************************)
(* # Lemmas to deal with sequences of intervals                               *)
(*                                                                            *)
(* `SeqOfItvs.list_a A B n`                                                   *)
(* : the first n pairs of left/right bounds from the sequences A and B        *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Definition ordered_itvs {R : realType} n (A B : R^nat) :=
  forall i j : 'I_n, (i < j)%N -> B i <= A j.

Module SeqOfItvs0.
Section ordering.
Context {R : realType} (A B : R^nat).

Definition lt_itv i j := (i == j) || (B i <= A j).

Definition ordered_indices n : seq nat := sort lt_itv (iota 0 n).

Definition g_nat n : nat -> nat := nth 0 (ordered_indices n).

Lemma g_nat_inj n : {in gtn n &, injective (g_nat n)}.
Proof.
move=> /= i j /[!inE] ni nj.
rewrite /g_nat /= /ordered_indices.
have : uniq (ordered_indices n) by rewrite sort_uniq// iota_uniq.
move/uniqP => /(_ 0) /[apply].
rewrite !inE !size_sort !size_iota.
exact.
Qed.

Lemma g_nat_ub n (i : 'I_n) : (g_nat n i < n)%N.
Proof.
apply/(@all_nthP _ [pred x | x < n]%N).
  by apply/allP => x /=; rewrite mem_sort mem_iota add0n leq0n.
by rewrite size_sort size_iota.
Qed.

Definition g n : {ffun 'I_n -> 'I_n} := [ffun i => Ordinal (g_nat_ub i)].

Lemma g_inj n : injectiveb (g n).
Proof.
apply/injectiveP => /= i j.
rewrite /g /= !ffunE.
move/(congr1 val)/g_nat_inj.
rewrite !inE => /(_ (ltn_ord i) (ltn_ord j)) ij.
exact/val_inj.
Qed.

From mathcomp Require Import perm.

Definition permg n : {perm 'I_n} := Perm (g_inj n).

Definition a_ord n : 'I_ n -> R := A \o (fun x => g n x).

Definition a_ n (i : nat) : R := match Bool.bool_dec (i < n)%N true with
  | left H => a_ord (@Ordinal n _ H)
  | _ => A 0
  end.

Lemma ApermgE n (i : 'I_n) : A (permg n i) = a_ n i.
Proof.
rewrite /a_; case: Bool.bool_dec => /=; last by rewrite ltn_ord.
move=> ni; rewrite /a_ord/=; congr A.
by rewrite unlock/= (_ : Ordinal ni = i)//; exact/val_inj.
Qed.

Definition b_ord n : 'I_ n -> R := B \o (fun x => g n x).

Definition b_ n (i : nat) : R := match Bool.bool_dec (i < n)%N true with
  | left H => b_ord (@Ordinal n _ H)
  | _ => B 0
  end.

Lemma BpermgE n (i : 'I_n) : B (permg n i) = b_ n i.
Proof.
rewrite /b_; case: Bool.bool_dec => /=; last by rewrite ltn_ord.
move=> ni; rewrite /b_ord/=; congr B.
by rewrite unlock/= (_ : Ordinal ni = i)//; exact/val_inj.
Qed.

Lemma a_lt_b n i : (forall i, (i < n)%N -> A i < B i) ->
  (i < n)%N -> a_ n i < b_ n i.
Proof.
move=> AB ni.
by rewrite /a_ /b_; case: Bool.bool_dec => //= {}ni; exact: AB.
Qed.

Lemma ordered_itvs n (AB : forall i, (i < n)%N -> A i < B i)
    (tAB : trivIset `I_n (fun i => `]A i, B i[%classic)):
  ordered_itvs n (a_ n) (b_ n).
Proof.
move=> i j ij.
rewrite /a_ /b_; case: Bool.bool_dec => [ni|]; last first.
  by rewrite ltn_ord.
case: Bool.bool_dec => [nj|]; last by rewrite ltn_ord.
rewrite /a_ord /b_ord /=.
suff: lt_itv (g_nat n i) (g_nat n j).
  rewrite /lt_itv => /predU1P[|].
    move/g_nat_inj.
    rewrite !inE ni nj => /(_ erefl erefl) ji.
    by rewrite ji ltnn in ij.
  by rewrite /g/= !ffunE/=; exact.
apply: (@sorted_ltn_nth_in _ _ lt_itv) => //.
- move=> x y z.
  rewrite !mem_sort !mem_iota !add0n !leq0n/= => xn yn zn.
  rewrite /lt_itv => /predU1P[->|yx].
    move=> /predU1P[->|->].
      by rewrite eqxx.
    by rewrite orbT.
  move=> /predU1P[<-|xz].
    by rewrite yx orbT.
  have [->//|yz/=] := eqVneq y z.
  by rewrite (le_trans yx)// (le_trans _ xz)// ltW//; exact: AB.
- apply: (@sort_sorted_in _ [pred x | x < n]%N).
    move=> x y; rewrite !inE => xn yn.
    rewrite /lt_itv; have [//|/= xy] := eqVneq x y.
    apply/orP/disjoint_itv_le; [exact: AB..|].
    by move/trivIsetP : tAB => /(_ (Ordinal xn) (Ordinal yn)); exact.
  by apply/allP => /= y; rewrite mem_iota leq0n.
- by rewrite inE size_sort size_iota.
- by rewrite inE size_sort size_iota.
Qed.

Lemma sort_keep_trivIset n :
  trivIset `I_n (fun i => `]A i, B i[%classic) ->
  trivIset `I_n (fun i => `]a_ n i, b_ n i[%classic).
Proof.
move=> tAB.
apply/trivIsetP => /= i j ni nj ij.
rewrite /a_ /b_; case: Bool.bool_dec => //= {}ni.
rewrite /a_ord /b_ord/=; case: Bool.bool_dec => //= {}nj.
move/trivIsetP : tAB; apply => //=.
apply: contra ij => /eqP.
have := g_inj n => /injectiveP g_inj H.
have /(_ _)/(congr1 val)/eqP := g_inj (Ordinal ni) (Ordinal nj).
apply.
exact/val_inj.
Qed.

End ordering.
End SeqOfItvs0.

Module SeqOfItvs.

(* in this section, we define ordered lists from sequences of unordered bounds *)
Section list_of_bounds.
(* A is the (unordered) sequence of left bounds,
   B is the (unordered) sequence of right bounds *)
Context {R : realType} (A B : R^nat).

(* unordered tuple of (left, right) bounds,
   the original index is recorded as a third component *)
Definition tuple_ABi n := [tuple ((A i, B i), nat_of_ord i) | i < n].

Lemma unzip2_ABi n : unzip2 (tuple_ABi n) = iota 0 n.
Proof.
by rewrite -val_enum_ord /tuple_ABi /unzip2 -[in LHS]map_comp/=; exact: eq_map.
Qed.

(* ordered list of (left, right) bounds,
   the third component records the original index *)
Definition left_lt {T1 T2} := fun x y : R * T1 * T2 => x.1.1 <= y.1.1.
Definition list_abi n := sort left_lt (tuple_ABi n).

Lemma nth_abiE def n i : (i < n)%N ->
  let p := nth (def, def, 0%N) (list_abi n) i in
  [/\ p.1.1 = A p.2, p.1.2 = B p.2 & (p.2 < n)%N].
Proof.
have abE : list_abi n =i tuple_ABi n.
  by apply: perm_mem; rewrite perm_sort; exact: perm_refl.
move=> ilen p.
have isize : (i < size (list_abi n))%N by rewrite size_tuple.
have : p \in tuple_ABi n by rewrite -(abE p); exact: mem_nth.
by move/mapP => [m _] ->; split => /=.
Qed.

(* ordered list of left bounds *)
Definition list_a n := unzip1 (unzip1 (list_abi n)).

Lemma sorted_list_a n : sorted <=%R (list_a n).
Proof. by rewrite !sorted_map sort_sorted//= => ? ?/=; rewrite le_total. Qed.

(* ordered list of right bounds *)
Definition list_b n := unzip2 (unzip1 (list_abi n)).

(* original indices after reordering *)
Definition list_idx n := unzip2 (list_abi n).

Lemma list_b_nth_idx d n :
  list_b n = [seq nth d [tuple B i | i < n] i | i <- list_idx n].
Proof.
rewrite /list_b.
rewrite /unzip2.
rewrite -2!map_comp.
apply/eq_in_map => /= i.
rewrite /list_abi mem_sort => /mapP[j _ ->]/=.
by rewrite nth_mktuple.
Qed.

Let list_idx_uniq n d (s : list nat) :
  list_abi n = [seq nth (d, d, 0) (tuple_ABi n) i | i <- s] ->
  (forall k, k \in s -> (k < n)%N) ->
  list_idx n = s.
Proof.
rewrite /list_idx.
move/(congr1 unzip2) => -> sn.
apply/(@eq_from_nth _ 0); first by rewrite !size_map.
move=> i; rewrite !size_map => si.
do 2 rewrite (nth_map 0) ?size_map//.
have ? : ((s`_i)%R < n)%N by rewrite sn//; exact/mem_nth.
rewrite snd_map ?size_tuple//.
rewrite (nth_map 0) ?size_tuple//.
rewrite /tuple_ABi.
rewrite /tnth/=.
rewrite [X in (X`_ _).2](_ : _ = [seq (A i0, B i0, i0) | i0 <- iota 0 n]).
  by rewrite (map_comp (fun i0 => (A i0, B i0, i0))) -val_enum_ord.
rewrite (nth_map 0) ?size_iota//.
by rewrite nth_iota// K1.
Qed.

Lemma perm_list_idx n : perm_eq (list_idx n) (iota 0 n).
Proof.
set d : R := 0.
have [q H1 H2] := perm_iota_sort left_lt (d, d, 0) (tuple_ABi n).
have qn k : k \in q -> (k < n)%N.
  by rewrite (perm_mem H1) mem_iota leq0n/= add0n size_tuple card_ord.
move: H1; rewrite size_tuple.
apply: perm_trans.
by rewrite (list_idx_uniq H2).
Qed.

Lemma mem_list_idx_ub n i : i \in list_idx n -> (i < n)%N.
Proof.
by rewrite (perm_mem (perm_list_idx n)) mem_iota leq0n/= add0n.
Qed.

Lemma list_b_idx n : list_b n = [seq B i | i <- list_idx n].
Proof.
rewrite (list_b_nth_idx 0); apply/eq_in_map => i iq.
by rewrite (nth_mktuple _ _ (Ordinal (mem_list_idx_ub iq))).
Qed.

Definition list_cd c d n := zip (c :: list_b n) (rcons (list_a n) d).

Let size_list_cd {T} (mp : R * R -> T) c d n :
  size (map mp (list_cd c d n)) = n.+1.
Proof.
rewrite size_map size_zip size_rcons/= !size_map minnn.
by rewrite size_tuple.
Qed.

Definition list_c c d n := unzip1 (list_cd c d n).

Definition list_d c d n := unzip2 (list_cd c d n).

End list_of_bounds.

(* ordering of interval bounds *)
Section interval_bounds.
Context {R : realType} (A B : R^nat).

Definition a_ def n := nth def (list_a A B n).

Lemma a_default def m n : (m >= n)%N -> a_ def n m = def.
Proof. by move=> mn; rewrite /a_ nth_default// size_tuple. Qed.

Lemma a_nondecreasing def n i j : (i < n)%N -> (j < n)%N -> (i <= j)%N ->
  a_ def n i <= a_ def n j.
Proof.
move=> ni nj ij.
by rewrite le_sorted_leq_nth ?inE ?size_tuple// sorted_list_a.
Qed.

Definition b_ def n := nth def (list_b A B n).

Lemma b_default def m n : (m >= n)%N -> b_ def n m = def.
Proof. by move=> mn; rewrite /b_ nth_default// size_tuple. Qed.

Definition idx n := nth 0 (list_idx A B n) : nat -> nat.

Lemma idx_bij n : exists idx_idxV : ('I_n -> 'I_n) * ('I_n -> 'I_n),
  [/\ (forall i (iltn1 : (i < n)%N), idx n i = idx_idxV.1 (Ordinal iltn1)),
      cancel idx_idxV.1 idx_idxV.2 &
      cancel idx_idxV.2 idx_idxV.1].
Proof.
have abE : (list_abi A B n) =i (tuple_ABi A B n).
  by apply: perm_mem; rewrite perm_sort; exact: perm_refl.
pose d : R := 0.
have idx_lt (i : 'I_ n) : (idx n i < n)%N.
  rewrite /idx /list_idx.
  have isize : (i < size (list_abi A B n))%N.
     by rewrite size_sort size_tuple.
  rewrite /idx.
  rewrite (nth_map (d, d, 0))//.
  have : nth (d, d, 0%N) (list_abi A B n) i \in tuple_ABi A B n.
    by rewrite -(abE _); exact: mem_nth.
  by move/mapP => [m _] ->/=; exact: ltn_ord.
pose idx_ord (i : 'I_n) := Ordinal (idx_lt i).
pose idx_inv (j : nat) := index j (list_idx A B n).
have idx_inv_lt (j : 'I_n) : (idx_inv j < n)%N.
  rewrite /idx_inv.
  have : (size (list_idx A B n) <= n)%N by rewrite size_tuple.
  move/ltn_leq_trans; apply.
  rewrite index_mem.
  rewrite (@perm_mem _ _ (iota 0 n)).
    exact: perm_list_idx.
  by rewrite mem_iota leq0n/=.
pose idx_ord_inv j := Ordinal (idx_inv_lt j).
have idxE (i : 'I_n) : idx n i = idx_ord i by [].
exists (idx_ord, idx_ord_inv); split => //.
- move=> x/=.
  destruct n; first by case: x.
  rewrite -(inord_val (idx_ord x)) -(inord_val (idx_ord_inv _))/=.
  rewrite -[RHS](inord_val x); congr inord; rewrite /idx_inv inordK//.
  rewrite nthK//; last by rewrite inE size_tuple.
  rewrite (@perm_uniq _ _ (iota 0 n.+1)).
    have : perm_eq (list_abi A B n.+1) (tuple_ABi A B n.+1).
      by rewrite perm_sort.
    move/(perm_map snd)/perm_trans; apply.
    by rewrite -(unzip2_ABi A B).
  exact: iota_uniq.
- move=> x/=.
  destruct n; first by case: x.
  rewrite -(inord_val (idx_ord_inv x)) -(inord_val (idx_ord _))/=.
  rewrite -[RHS](inord_val x) ; congr inord; rewrite /idx_inv inordK//.
    exact: idx_inv_lt.
  apply: nth_index.
  suff -> : list_idx A B n.+1 =i iota 0 n.+1.
    by rewrite mem_iota leq0n/=.
  rewrite -(unzip2_ABi A B).
  exact: eq_mem_map.
Qed.

Let abi_nth def n i :
  (a_ def n i, b_ def n i, idx n i) = nth (def, def, 0) (list_abi A B n) i.
Proof.
rewrite -(zip_unzip (list_abi A B n)) -(zip_unzip (unzip1 _)).
by rewrite !nth_zip ?size_zip ?size_map ?minnn.
Qed.

Lemma a_nth def n i : a_ def n i = (nth (def, def, 0) (list_abi A B n) i).1.1.
Proof. by rewrite -abi_nth. Qed.

Lemma b_nth def n i : b_ def n i = (nth (def, def, 0) (list_abi A B n) i).1.2.
Proof. by rewrite -abi_nth. Qed.

Lemma idx_nth def n i : idx n i = (nth (def, def, 0) (list_abi A B n) i).2.
Proof. by rewrite -abi_nth. Qed.

Lemma a_lt_b def n i : (forall i, A i < B i) ->
  (i < n)%N -> a_ def n i < b_ def n i.
Proof.
move=> AB ni.
rewrite a_nth b_nth.
have [-> -> _] := nth_abiE A B def ni.
exact/AB.
Qed.

Lemma a_le_b def n i : (forall i, A i < B i) -> a_ def n i <= b_ def n i.
Proof.
move=> AB.
have [ni|ni] := leqP n i; first by rewrite a_default// b_default.
exact/ltW/a_lt_b.
Qed.

Let perm_AB_ab def n : perm_eq
  [tuple `]A i, B i[%classic | i < n]
  [tuple `]a_ def n i, b_ def n i[%classic | i < n].
Proof.
rewrite perm_sym; apply/(perm_iotaP set0).
exists (list_idx A B n).
  rewrite size_tuple.
  rewrite /list_idx.
  apply: (perm_trans (@perm_map _ _ snd (list_abi A B n) (tuple_ABi A B n) _)).
    by rewrite perm_sort.
  by rewrite -(unzip2_ABi A B).
apply: (@eq_from_nth _ set0); first by rewrite !size_tuple.
move=> j; rewrite size_tuple => jn.
rewrite (nth_mktuple _ _ (Ordinal jn))/= -map_comp.
rewrite (nth_map (def, def, 0)); first by rewrite size_tuple.
rewrite a_nth b_nth.
have [-> -> idn] := nth_abiE A B def jn.
rewrite /comp/=.
by rewrite (nth_mktuple _ _ (Ordinal idn)).
Qed.

Let sort_keep_trivIset def n :
  trivIset [set: nat] (fun i => `]A i, B i[%classic) ->
  trivIset `I_n (fun i => `]a_ def n i, b_ def n i[%classic).
Proof.
move=> AB.
apply/trivIsetP => /= i j ni nj ij.
have := perm_AB_ab def n.
move/(@perm_eq_trivIset_ord _ n _ _ `I_n).
move=> /(_ (@subset_refl _ `I_n)) => H.
have : trivIset `I_n (nth set0 [tuple `]A i0, B i0[%classic | i0 < n]).
  apply/trivIsetP => /= a b na nb ab.
  rewrite (nth_mktuple _ _ (Ordinal na)) (nth_mktuple _ _ (Ordinal nb))/=.
  by move/trivIsetP : AB; exact.
move/H => /trivIsetP => /(_ _ _ ni nj ij).
by rewrite (nth_mktuple _ _ (Ordinal ni))/= (nth_mktuple _ _ (Ordinal nj))/=.
Qed.

Let a_nondecreasing_b_nondecreasing def n i j : (i < n)%N -> (j < n)%N ->
  (forall i, A i < B i) ->
  trivIset [set: nat] (fun i => `]A i, B i[%classic) ->
  a_ def n i <= a_ def n j ->
  b_ def n i <= b_ def n j.
Proof.
move=> ni nj /(@a_lt_b def n) a_b_ trab Ha_.
have [->//|ij] := eqVneq i j.
have H2 := a_b_ j nj.
rewrite leNgt; apply/negP => abs.
have /trivIsetP/(_ i j ni nj ij) := @sort_keep_trivIset def n trab.
pose x := (a_ def n j + b_ def n j) / 2.
rewrite -subset0 => /(_ x)[].
split.
  rewrite /= in_itv/= /x.
  apply/andP; split.
    by rewrite (le_lt_trans Ha_)// midf_lt.
  by rewrite (le_lt_trans _ abs)// midf_le// ltW.
by rewrite /= in_itv/= /x !midf_lt.
Qed.

Lemma sorted_B_list_idx n : (forall i, A i < B i) ->
  trivIset [set: nat] (fun i => `]A i, B i[%classic) ->
  sorted <=%R [seq B j | j <- list_idx A B n].
Proof.
move=> a_b_ trab.
apply/(sortedP 0) => i.
have nn : size (list_idx A B n) = n.
  by rewrite (perm_size (perm_list_idx A B n)) size_tuple.
rewrite size_map [in X in X -> _]/= nn => ti.
rewrite (nth_map 0)//.
  by rewrite nn (leq_trans _ ti).
rewrite [in leRHS](nth_map 0)//.
  by rewrite nn.
have : a_ 0 n i <= a_ 0 n i.+1 by rewrite a_nondecreasing// (leq_trans _ ti).
have ni : (i < n)%N by rewrite (leq_trans _ ti).
move/(@a_nondecreasing_b_nondecreasing 0 n i i.+1 ni ti a_b_ trab).
rewrite /b_ (list_b_nth_idx A B 0).
rewrite [in X in _ <= X -> _](nth_map 0)//.
  by rewrite nn.
rewrite [in X in X <= _ -> _](nth_map 0)//.
  by rewrite nn (leq_trans _ ti).
have nin : (((list_idx A B n)`_i)%R < n)%N.
  rewrite (@mem_list_idx_ub _ A B)//.
  apply/(nthP 0); exists i => //.
  by rewrite nn.
rewrite (nth_mktuple _ _ (Ordinal nin))/=.
have ni1n : (((list_idx A B n)`_i.+1)%R < n)%N.
  rewrite (@mem_list_idx_ub _ A B)//.
  apply/(nthP 0); exists i.+1 => //.
  by rewrite nn.
by rewrite (nth_mktuple _ _ (Ordinal ni1n)).
Qed.

Lemma sorted_list_b n : (forall i, A i < B i) ->
  trivIset [set: nat] (fun i => `]A i, B i[%classic) ->
  sorted <=%R (list_b A B n).
Proof.
by move=> AB trAB; rewrite list_b_idx; exact: sorted_B_list_idx.
Qed.

Lemma b_nondecreasing def n i j : (forall i, A i < B i) ->
  trivIset [set: nat] (fun i => `]A i, B i[%classic) ->
  (i < n)%N -> (j < n)%N -> (i <= j)%N ->
  b_ def n i <= b_ def n j.
Proof.
move=> AB trAB ni nj ij.
by rewrite le_sorted_leq_nth ?inE ?size_tuple// sorted_list_b.
Qed.

Lemma inf_le_a def c : c <= def ->
  (forall i, A i < B i) ->
  (forall i, c <= A i) ->
  (forall n i, c <= a_ def n i).
Proof.
move=> cdef AB cA_ n i.
have [ni|] := leqP n i; first by rewrite a_default.
move/(nth_abiE A B def) => [+ _ _].
rewrite -a_nth -idx_nth -/a_ => ->.
rewrite leNgt; apply/negP => Ac.
set x := (A (idx n i) + minr (B (idx n i)) c) / 2.
have : x < c.
  rewrite /x [in ltRHS](splitr c) mulrDl ltr_leD// ?ltr_pM2r ?ler_pM2r//.
  by rewrite ge_min lexx orbT.
apply/negP; rewrite -leNgt.
have : x \in `]A (idx n i), B (idx n i)[.
  rewrite in_itv/=; apply/andP; split.
    by rewrite midf_lt// lt_min AB Ac.
  rewrite (splitr (B _)) /x mulrDl ltr_leD// ?ltr_pM2r ?ler_pM2r//.
  by rewrite ge_min lexx.
rewrite in_itv/= => /andP[Ax _].
by rewrite (le_trans _ (ltW Ax)).
Qed.

Lemma b_le_sup def d : def <= d ->
  (forall i, A i < B i) ->
  (forall i, B i <= d) ->
  (forall n i, b_ def n i <= d).
Proof.
move=> ddef AB B_d n i.
have [ni|] := leqP n i; first by rewrite b_default.
move/(nth_abiE A B def) => [_ + _].
rewrite -b_nth -idx_nth -/b_ => ->.
rewrite leNgt; apply/negP => Bd.
set y := (maxr (A (idx n i)) d + B (idx n i)) / 2.
have : d < y.
  rewrite /y [in ltLHS](splitr d) mulrDl ler_ltD// ?ltr_pM2r ?ler_pM2r//.
  by rewrite le_max lexx orbT.
apply/negP; rewrite -leNgt.
have : y \in `]A (idx n i), B (idx n i)[.
  rewrite in_itv/=; apply/andP; split.
    rewrite (splitr (A _)) /y mulrDl ler_ltD// ?ltr_pM2r ?ler_pM2r//.
    by rewrite le_max lexx.
  by rewrite midf_lt// gt_max Bd AB.
by rewrite in_itv/= => /andP[_ /ltW] /le_trans; apply.
Qed.

Lemma b_le_a d :
  (forall i, A i < B i) ->
  trivIset [set: nat] (fun i => `]A i, B i[%classic) ->
  (forall i, B i <= d) ->
  forall n i, b_ d n i <= a_ d n i.+1.
Proof.
(* disjoint_contiguous_itvs *)
move=> AB trAB B_d n i.
have [ni|iltn] := leqP n.-1 i.
  rewrite a_default.
    by move: ni; rewrite -subn1 leq_subLR add1n.
  exact: b_le_sup.
rewrite leNgt; apply/negP => aibi.
(* TODO: take out, seems to depend only on sorted_b *)
have : `]a_ d n i, b_ d n i[ `&` `]a_ d n i.+1, b_ d n i.+1[ !=set0.
  rewrite [X in X !=set0](_ : _ = [set` `]a_ d n i.+1, b_ d n i[]).
    rewrite -set_itvI/=.
    rewrite /Order.meet/=.
    apply/set_itvP => r/=.
    congr (_ \in _).
    rewrite join_r.
      rewrite bnd_simp /a_.
      rewrite sorted_leq_nth ?inE//.
      - exact: le_trans.
      - exact: sorted_list_a.
      - by rewrite size_tuple (leq_trans iltn)// leq_pred.
      - by rewrite size_tuple; destruct n.
    rewrite meet_l// bnd_simp.
    rewrite sorted_leq_nth ?inE//.
    - exact: le_trans.
    - exact: sorted_list_b.
    - by rewrite size_tuple (leq_trans iltn)// leq_pred.
    - by rewrite !size_tuple; destruct n.
  exists ((a_ d n i.+1 + b_ d n i) / 2) => /=.
  by rewrite in_itv/= midf_lt//= midf_lt.
rewrite /a_ /b_ /list_a /list_b.
have /(@perm_eq_trivIset _ _ _ setT (subsetT _)) := perm_AB_ab d n.
have triv_cgitv : trivIset [set: nat]
   [eta nth set0 [tuple `]A i1, B i1[%classic | i1 < n]].
  apply/trivIsetP.
  move=> j1 j2 _ _ => j12.
  have [nj1|j1n] := ltnP j1 n; last first.
    by rewrite nth_default ?size_tuple ?set0I.
  have [nj2|j2n] := ltnP j2 n; last first.
    by rewrite [X in _ `&` X]nth_default ?size_tuple ?setI0.
  rewrite (nth_mktuple _ _ (Ordinal nj1)) (nth_mktuple _ _ (Ordinal nj2))/=.
  by move/trivIsetP : trAB; exact.
move/(_ triv_cgitv).
move/trivIsetP.
move/(_ _ _ I I (negbT (ltn_eqF (ltnSn i)))).
have ni : (i < n)%N by rewrite (leq_trans iltn)// leq_pred.
have ni1 : (i.+1 < n)%N by rewrite -(@prednK n) ?(leq_ltn_trans _ ni).
rewrite (nth_mktuple _ _ (Ordinal ni))/= (nth_mktuple _ _ (Ordinal ni1))//=.
move=> H /set0P/negP.
exact/negP/eqP.
Qed.

Definition c_ c d n j := nth d (list_c A B c d n) j.

Lemma c_default c d m n : (m > n)%N -> c_ c d n m = d.
Proof. by move=> mn; rewrite /c_ nth_default// size_tuple. Qed.

Lemma cbE c d n j : c_ c d n j = if j == 0 then c else b_ d n j.-1.
Proof.
case: j => [|j/=].
  rewrite eqxx.
  rewrite /c_ /list_c unzip1_zip//=.
  by rewrite size_rcons !size_map.
have [nj|jn] := leqP n.+1 j.+1.
  rewrite c_default//.
  by rewrite b_nth !nth_default// size_tuple -ltnS.
rewrite /c_ /list_c.
by rewrite unzip1_zip/=; first by rewrite size_rcons/= !size_map.
Qed.

Definition d_ c d n j := nth d (list_d A B c d n) j.

Lemma d_default c d m n : (m > n)%N -> d_ c d n m = d.
Proof. by move=> mn; rewrite /d_ nth_default// size_tuple. Qed.

Lemma daE c d n j : d_ c d n j = a_ d n j.
Proof.
rewrite /d_ /list_d.
rewrite unzip2_zip; first by rewrite size_rcons/= !size_map.
rewrite nth_rcons !size_tuple.
case: ifPn => [//|].
rewrite if_same /a_ -leqNgt => nj.
by rewrite -/(a_ _ _ _) a_default.
Qed.

End interval_bounds.
End SeqOfItvs.
