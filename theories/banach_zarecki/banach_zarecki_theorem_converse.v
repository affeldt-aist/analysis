From HB Require Import structures.
From Stdlib Require Import Bool.
From mathcomp Require Import boot order interval_inference ssralg ssrnum.
From mathcomp Require Import ssrint interval archimedean perm finmap.
#[warning="-warn-library-file-internal-analysis"]
From mathcomp Require Import unstable.
From mathcomp Require Import boolp classical_sets functions contra cardinality.
From mathcomp Require Import reals topology normedtype ereal sequences derive.
From mathcomp Require Import measure real_measure borel_hierarchy.
From mathcomp Require Import numfun realfun measurable_realfun bz_mathcomp_extra.
From mathcomp Require Import absolute_continuity variation_extra.
From mathcomp Require Import banach_zarecki_lemma2.
From mathcomp Require Import banach_zarecki_lemma3 banach_zarecki_lemma5.
From mathcomp Require Import banach_zarecki_lemma4 (* for contiguous intervals *).
From mathcomp Require Import mesh oscillation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Import MeasurableR.

Section lemmas.
Context {R : realType}.

Lemma le_bounded_variation (a b : R) f : b <= a -> bounded_variation a b f.
Proof.
rewrite le_eqVlt => /predU1P[->|ba].
  exact: bounded_variationxx.
exists (variation a b f [:: a]).
move=> /= r [s].
move/itv_partition_le.
by rewrite leNgt ba.
Qed.

End lemmas.

Section banachS.
Context {R : realType}.
Local Notation mu := (@lebesgue_measure R).
Implicit Types (a b : R) (f : R -> R) (P : set R).

(* Banach's (S) condition *)
(* ref: Vasile Ene, Real Functions - Current Topics
        p.71, Chapter 2, Section 2.18, Definition 2.18.3,
        Stanislaw Saks, Theory of the Integral, second revised edition, *)

Definition banachS P f := forall e : R, 0 < e ->
  exists d, 0 < d /\
   forall Z : set R, Z `<=` P -> (mu Z < d%:E)%E -> (mu (f @` Z) < e%:E)%E.

Definition banachS_measurable P f := forall e : R, 0 < e ->
  exists d, 0 < d /\
   forall Z : set R, Z `<=` P -> R.-open.-measurable P ->
    (mu Z < d%:E)%E -> (mu (f @` Z) < e%:E)%E.

Lemma banachSP P f : R.-open.-measurable P ->
 (banachS P f <-> banachS_measurable P f).
Proof.
move=> mA; split=> hf r r0.
- have [d [d0 bd]] := hf r r0.
  exists d; split => // Z ZP mP Zd.
  exact: bd.
have [/= d [d0 bd]] := hf r r0.
exists d; split => // Z ZP Zd.
have Zoo : (mu (f @` Z) < +oo)%E.
(*
  by apply: (lt_trans Zd); rewrite ltry.

have [A [A0oo ZA oA ndA muZE]] := lebesgue_measure_Gdelta_approx Zoo.
rewrite /mu/lebesgue_stieltjes_measure/measure_extension.
rewrite muZE.
move=> /null_approx[H mH [EH H0]].
  have mAH : R.-open.-measurable (A `&` H) by exact: measurableI.
  have muAH : mu (A `&` H) = 0%E.
    by apply/eqP; rewrite eq_le measure_ge0 andbT -H0 le_measure ?inE//.
  apply/eqP; rewrite eq_le measure_ge0 andbT.
  rewrite -(hf _ (@subIsetl _ A H) mAH muAH).
  rewrite le_outer_measure//.
  apply: image_subset => x Ex.
  by split; [exact: EA | exact: EH].
- by move=> _; exact: hf EA.
*)
Abort.

End banachS.

Section ene6_converse.
Context {R : realType}.
Variables a b : R.
Hypotheses ab : a < b.

Local Notation mu := (@lebesgue_measure R).

Variable f : R -> R.

Let H := fun x => fine (total_variation a ^~ f x).

(* lemma6(i) *)
Lemma ene6_converse :
  {within `[a, b], continuous f} ->
  bounded_variation a b f ->
  measurable_lusinN `[a, b] H -> measurable_lusinN `[a, b] f.
Proof.
move=> cf abf.
move=> lusinNH Z Zab/= mZ mZ0.
have muZ_lty : ((wlength idfun)^*%mu Z < +oo)%E.
  move: mZ0.
  rewrite /mu/=.
  rewrite /lebesgue_stieltjes_measure.
  by rewrite /measure_extension => ->.
move : muZ_lty => /(@lebesgue_measure_Gdelta_approx R Z).
move=> [G [G0oo ZG oG Gnonincreasing muZ]].
pose Z1 := `]a, b[ `&` \bigcap_i G i.
suff: mu (f @` Z1) = 0.
  move=> mfZ1.
  apply/eqP; rewrite eq_le measure_ge0 andbT.
  rewrite -mfZ1.
  rewrite le_outer_measure//.
  rewrite /Z1.
  apply: image_subset.
  rewrite -bigcapIr//.
  apply: sub_bigcap => i _.
  rewrite subsetI; split => //.
  admit.
have H1 : mu (H @` Z1) = mu (\bigcap_i (H @` (G i))) /\
       mu (\bigcap_i (H @` (G i))) = 0.
  split.
    have := @measure_image_nondecreasing_fun R a b H ab _ G.
    (* mismatch Z1 should be an intersection of G's... *)
    admit.

(*      rewrite fine_le//.
      + apply/bounded_variationP => //.
        exact: bounded_variationl abf.
      + apply/bounded_variationP => //.
        exact: bounded_variationl abf.
      + apply: (total_variation_nondecreasing f) => //; rewrite ?in_itv/=.
        by rewrite xa/=; exact: xb.
        by rewrite ya/=; exact: yb.
    - exact: total_variation_continuous.
    - move=> k.*)

  admit.
have H2 : mu (H @` G i) @[i --> \oo] --> 0%E.
  admit.
pose G_ i := \bigcup_j (open_disjoint_itv (oG i) j).
have H3 i :
  mu (f @` Z1) = mu (f @` (\bigcup_j (Z1 `&` (open_disjoint_itv (oG i) j)))).
  admit.
have H4 i :
    (mu (f @` (\bigcup_j (Z1 `&` (open_disjoint_itv (oG i) j)))) <=
    \sum_(j <oo) (mu^* )%mu (f @` (Z1 `&` (open_disjoint_itv (oG i) j))))%E.
  admit.
have H5 i :
    (\sum_(j <oo) (mu^* )%mu (f @` (Z1 `&` (open_disjoint_itv (oG i) j))) <
    \sum_(j <oo) oscillation f (closure (open_disjoint_itv (oG i) j)))%E.
  admit.
have H6 i :
    (\sum_(j <oo) oscillation f (closure (open_disjoint_itv (oG i) j)) =
    mu (H @` G_ i))%E.
  admit.
apply/eqP; rewrite eq_le measure_ge0 andbT.
Admitted.

End ene6_converse.

(* ref: Theory of the Integral, Stanislaw Saks *)
Section Saks.
Context {R : realType}.

(* p.225, Chapter VII, Theorem 6.1 *)
Lemma abs_cont_lusinN (a b : R) (f : R -> R) :
  abs_cont a b f -> measurable_lusinN `[a, b] f.
Proof.

Abort.

End Saks.

Lemma le_path_disjoint_itvoo {R : realType} a (s : seq R) (d : nat -> R * R) :
  path <=%R a s ->
  forall n m, (n < size s)%N -> (m < size s)%N -> n != m ->
   disjoint_itv
        `]nth (d n).1 (a :: s) n, nth (d n).2 s n[
        `]nth (d m).1 (a :: s) m, nth (d m).2 s m[.
Proof.
move=> ps n m ns ms nm.
wlog nltm : n m ns ms nm / (n < m)%N.
  move: nm.
  rewrite neq_ltn => /orP[nm|mn].
    by apply => //; rewrite neq_ltn; apply/orP; left.
  move=> wlogH; rewrite /disjoint_itv disj_set_sym; apply: wlogH => //.
  by rewrite neq_ltn; apply/orP; left.
apply: lt_disjoint => x y.
rewrite !in_itv/= => /andP[_ xn] /andP[+ _].
apply: le_lt_trans.
apply/ltW/(lt_le_trans xn).
rewrite (set_nth_default (d n).2).
  exact: (ltn_trans ms).
move: nltm.
rewrite leq_eqVlt => /predU1P[<-//|n1m].
case: m ms nm n1m => //.
move=> m/= m1s nm1.
rewrite ltnS => nm.
have/path_sorted := ps.
rewrite le_sorted_pairwise.
move/pairwiseP.
apply => //.
exact: ltn_trans m1s.
Qed.

Lemma le_path_trivIset_itvoo {R : realType} a (s : seq R) (d : nat -> R * R) :
  path <=%R a s ->
  trivIset `I_(size s)
        (fun n => `]nth (d n).1 (a :: s) n, nth (d n).2 s n[%classic).
Proof.
move=> ps.
rewrite trivIsetP => i j /= ilts jlts ij.
apply/disj_set2P.
exact: (le_path_disjoint_itvoo _ ps).
Qed.

Section BZ_converse.

Context {R : realType}.
Variables a b : R.
Implicit Type (f : R -> R).

Lemma abs_cont_continuous f : abs_cont a b f -> {within `[a, b], continuous f}.
Proof.
have [|] := leP b a.
  rewrite le_eqVlt => /predU1P[|].
    move=> -> _.
    rewrite set_itv1.
    exact: continuous_subspace1.
  move=> ba _.
  rewrite set_itv_ge.
    by rewrite bnd_simp -ltNge.
  exact: continuous_subspace0.
move=> ab acf.
apply/continuous_within_itvccP => //; split.
- move=> x xab.
  apply/cvg_ballP => e e0.
  have [d'] := acf (PosNum e0).
  set d := minr (minr (x - a) (b - x)) (d'%:num / 4).
  have d0 : 0 < d.
    rewrite !lt_min -andb_assoc; apply/and3P; split.
    + rewrite subr_gt0.
      by move: xab; rewrite in_itv/= => /andP[].
    + rewrite subr_gt0.
      by move: xab; rewrite in_itv/= => /andP[].
    by rewrite pmulr_lgt0.
  have dd' : d < d'%:num.
    rewrite gt_min; apply/orP; right.
    rewrite gtr_pMr// invf_lt1//.
    by rewrite (_ : 1 = 1%:R)// ltr_nat.
  set l := x - d.
  set r := x + d.
  have al : a <= l.
    rewrite lerBrDr -lerBrDl.
    by rewrite !ge_min lexx.
  have rb : r <= b.
    rewrite -lerBrDl.
    by rewrite !ge_min lexx orbT.
  have H : [/\ forall i : nat, (i < 1)%N ->
                      (l, r).1 < (l, r).2 /\ `](l, r).1, (l, r).2[ `<=` `[a, b],
       trivIset `I_1 (fun=> `](l, r).1, (l, r).2[%classic)
     & \sum_(k < 1) ((l, r).2 - (l, r).1) < d'%:num].
    split.
    + move=> i _ /=; split.
        by rewrite ler_ltD// gtrN.
      apply: subset_itv; rewrite bnd_simp.
        by rewrite lerBDl -lerBDr !ge_min lexx.
      by rewrite -lerBDl !ge_min lexx orbT.
    + rewrite II1.
      by have := (@trivIset1 _ _ _ (fun=> `](l, r).1, (l, r).2[%classic)).
    rewrite big_ord1/=.
    rewrite /r (addrC x) addrKA opprK (splitr d'%:num) -!mulr2n.
    rewrite ltr_wMn2r//.
    apply: (@le_lt_trans _ _ (d'%:num / 4)).
      by rewrite ge_min lexx orbT.
    by rewrite ltr_pM2l// ltf_pV2 ?posrE// ltr_nat.
  move=> acfe.
  exists d => //.
  move=> z/=.
  rewrite ltr_norml.
  rewrite ltrBrDl ltrBlDr -/r => /andP[zr].
  rewrite ltrBlDr -ltrBlDl -/l => lz.
  rewrite /ball/=.
  have [|] := leP z x.
    rewrite le_eqVlt => /predU1P[<-|zx].
      by rewrite subrr normr0.
    move: (acfe 1%N (fun => (z, x))).
    rewrite !big_ord1/=; apply; split.
    + move=> _ _; split => //.
      apply: subset_itv; rewrite bnd_simp.
        exact/ltW/(le_lt_trans al lz).
      apply: ltW.
      by move: xab; rewrite in_itv/= => /andP[].
    + rewrite II1.
      by have := (@trivIset1 _ _ _ (fun => _)).
    apply: lt_trans dd'.
    by rewrite ltrBlDl -ltrBlDr.
  move=> xz.
  rewrite distrC.
  have := (acfe 1%N (fun => (x, z))).
  rewrite !big_ord1/=; apply; split.
  + move=> _ _; split => //.
    apply: subset_itv; rewrite bnd_simp.
      apply: ltW.
      by move: xab; rewrite in_itv/= => /andP[].
    exact/ltW/(lt_le_trans zr rb).
  + by rewrite II1; have  := (@trivIset1 _ _ _ (fun => _)).
    apply: lt_trans dd'.
    by rewrite ltrBlDl.
- apply/cvg_at_rightP => u [altu cvgua].
  apply/cvg_ballP => e e0.
  have [d acfe] := acf (PosNum e0).
  near=> N.
  rewrite /ball/= distrC.
  move: (acfe 1%N (fun => (a, u N))).
  rewrite !big_ord1/=; apply; split.
  + move=> ? _; split => //.
    apply: subset_itv; rewrite bnd_simp//.
    near: N.
    exact: (cvgr_le _ cvgua).
  + rewrite II1.
    exact: trivIset1.
  rewrite ltrBlDl.
  near: N.
  apply: (cvgr_lt _ cvgua).
    by rewrite ltrDl.
- apply/cvg_at_leftP => u [ultb cvgub].
  apply/cvg_ballP => e e0.
  have [d acfe] := acf (PosNum e0).
  near=> N.
  rewrite /ball/=.
  move: (acfe 1%N (fun => (u N, b))).
  rewrite !big_ord1/=; apply; split.
  + move=> ? _; split => //.
    apply: subset_itv; rewrite bnd_simp//.
    near: N.
    exact: (cvgr_ge _ cvgub).
  + rewrite II1.
    exact: trivIset1.
  rewrite ltrBlDl -ltrBlDr.
  near: N.
  apply: (cvgr_gt _ cvgub).
  by rewrite ltrBlDr ltrDl.
Unshelve. all: end_near. Qed.

(* Saks p.223 *)
Lemma abs_cont_bounded_variation f :
  abs_cont a b f -> bounded_variation a b f.
Proof.
move=> acf.
have [|ab] := leP b a.
  exact: le_bounded_variation.
have aleb := ltW ab.
apply/bounded_variationP => //.
rewrite ge0_fin_numE.
  exact: total_variation_ge0.
have := abs_cont_continuous acf.
move/[dup]/compact_EVT_max => /=[].
- by apply/set0P/neitvP; rewrite bnd_simp.
- exact: segment_compact.
move=> xM xMab xMmax.
move/compact_EVT_min => /=[].
- by apply/set0P/neitvP; rewrite bnd_simp.
- exact: segment_compact.
move=> xm xmab xmmin.
have[d/= acf1] := acf (PosNum (@ltr01 R)).
pose J := uniform_partition a b d%:num.
rewrite (@total_variation_sum _ _ _ f J).
  exact: itv_uniform_partition.
apply: lte_sum_pinfty; case; case.
  rewrite /= => _ _.
  rewrite (nth_map 0) ?size_enum_ord//.
  rewrite nth_enum_ord// mulr1.
  apply: (@le_lt_trans _ _ (1%:R%:E)); last exact: ltry.
  apply/ereal_supP => _ /= [_ [s + <-] <-].
  move=> ps.
  rewrite /variation.
  apply/ltW.
  rewrite lte_fin.
  rewrite big_mkord.
  apply: (acf1 (size s)
  (fun i => ((nth (a + (b - a) / (truncn ((b - a) / d%:num)).+1%:R) (a :: s) i),
 (nth (a + (b - a) / (truncn ((b - a) / d%:num)).+1%:R) (a :: s) i.+1)))).
  split.
  - move=> i ilts; split => /=.
      have [/pathP + _] := ps.
      exact.
    apply: subset_itv; rewrite bnd_simp.
      apply: (itv_partition_nth_ge _ _ ps).
      exact: (ltn_trans ilts).
    apply: (le_trans (itv_partition_le_ub _ ps _)) => //.
    rewrite -lerBrDl.
    apply: ler_piMr.
      by rewrite subr_ge0.
    rewrite invf_le1 => //.
    by rewrite (_: 1 = 1%:R)// ler_nat.
  - rewrite /=.
    have [/path_ltW paths _] := ps.
    exact: (@le_path_trivIset_itvoo _ _ _
  (fun i => ((a + (b - a) / (truncn ((b - a) / d%:num)).+1%:R),
             (a + (b - a) / (truncn ((b - a) / d%:num)).+1%:R)))
      paths).
  have : (0 < size s)%N.
    apply: (itv_partitionNnil _ ps).
    rewrite ltrDl.
    by rewrite divr_gt0 ?subr_gt0.
  set ss := size s.
  have : ss = size s by [].
  case: ss => // ss ss_size _.
  rewrite big_mknat.
  rewrite big_nat_recl//=.
  rewrite inordK//=.
  rewrite big_nat_cond.
  under eq_bigr.
    move=> i; rewrite andbT => /andP[_ iltss].
    rewrite inordK//.
    over.
    rewrite -big_nat_cond.
    rewrite telescope_sumr//.
    rewrite addrCA addrA addrAC addrA subrK.
    rewrite (_ :nth (a + (b - a) / (truncn ((b - a) / d%:num)).+1%:R) s ss
                 = nth a
              (a :: s) ss.+1).
      rewrite /=.
      apply: set_nth_default.
      by rewrite ss_size.
    rewrite ss_size.
    rewrite -last_nth.
    have [_ /eqP ->] := ps.
    rewrite addrAC subrr add0r.
    rewrite ltr_pdivrMr// mulrC -ltr_pdivrMr//.
    exact: truncnS_gt.
move=> n n1J _.
apply: (@le_lt_trans _ _ (1%:R%:E)); last exact: ltry.
apply/ereal_supP => _ /= [_ [s + <-] <-].
move: (n1J); rewrite size_tuple => n1J'.
rewrite (nth_map 0) ?size_enum_ord//.
  exact: ltn_trans n1J'.
rewrite nth_enum_ord.
  exact: ltn_trans n1J'.
rewrite (nth_map 0) ?size_enum_ord//.
rewrite nth_enum_ord// => ps.
rewrite /variation/=.
apply: ltW.
rewrite lte_fin.
rewrite big_mkord.
apply: (acf1 (size s)
(fun n0 =>
 ((nth (a + (b - a) * n.+2%:R / (truncn ((b - a) / d%:num)).+1%:R)
           (a + (b - a) * n.+1%:R / (truncn ((b - a) / d%:num)).+1%:R :: s) n0),
 (nth (a + (b - a) * n.+2%:R / (truncn ((b - a) / d%:num)).+1%:R) s n0)))).
rewrite/=; split.
- have [paths /eqP lasts] := ps.
  case => [s0|i ilts]; split.
  + move: paths.
    rewrite lt_path_sortedE => /andP[+ _].
    move/all_nthP.
    exact.
  + apply: subset_itv; rewrite bnd_simp.
      by rewrite /= lerDl !mulr_ge0// subr_ge0.
    apply: (le_trans (itv_partition_le_ub _ ps s0)).
    rewrite -lerBrDl -mulrA.
    apply: ler_piMr.
      by rewrite subr_ge0.
    by rewrite ler_pdivrMr// mul1r ler_nat.
  + move: paths.
    move/pathP.
    exact.
  + apply: subset_itv; rewrite bnd_simp/=.
      apply: ltW.
      apply: (le_lt_trans _ (itv_partition_gt_lb _ ps i)).
        by rewrite lerDl !mulr_ge0// subr_ge0.
      by rewrite ltrD2l ltr_pM2r// ltr_pM2l ?subr_gt0// ltr_nat.
    apply: (le_trans (itv_partition_le_ub _ ps ilts)).
    rewrite -lerBrDl -mulrA; apply: ler_piMr.
      by rewrite subr_ge0.
    by rewrite ler_pdivrMr// mul1r ler_nat.
- have [/path_ltW paths _] := ps.
  exact: (@le_path_trivIset_itvoo _ _ _
  (fun i => ((a + (b - a) * n.+2%:R / (truncn ((b - a) / d%:num)).+1%:R),
             (a + (b - a) * n.+2%:R / (truncn ((b - a) / d%:num)).+1%:R)))
      paths).
have : (0 < size s)%N.
  apply: (itv_partitionNnil _ ps).
  rewrite ltrD2l.
  rewrite ltr_pM2r.
    by rewrite invr_gt0 (_ : 0 = 0%:R)// ltr_nat.
  rewrite ltr_pM2l ?subr_gt0//.
  by rewrite ltr_nat.
set ss := size s.
have : ss = size s by [].
case: ss => // ss ss_size _.
rewrite big_mknat.
rewrite big_nat_recl//=.
rewrite inordK//=.
rewrite big_nat_cond.
under eq_bigr.
  move=> i; rewrite andbT => /andP[_ iltss].
  rewrite inordK//.
  over.
rewrite -big_nat_cond.
rewrite telescope_sumr//.
rewrite addrCA addrA addrAC addrA subrK.
rewrite (_ :nth (a + (b - a) * n.+2%:R / (truncn ((b - a) / d%:num)).+1%:R) s ss
   = nth (a + (b - a) * n.+2%:R / (truncn ((b - a) / d%:num)).+1%:R)
((a + (b - a) * n.+1%:R / (truncn ((b - a) / d%:num)).+1%:R) :: s) ss.+1)//.
rewrite ss_size.
rewrite -last_nth.
have [_ /eqP ->] := ps.
rewrite (addrC a) addrKA.
rewrite -mulrBl -mulrBr -natrB// subSnn mulr1.
rewrite ltr_pdivrMr// mulrC -ltr_pdivrMr//.
exact: truncnS_gt.
Qed.

Local Notation mu := (@lebesgue_measure R).
Local Notation mue := ((@wlength R idfun)^*)%mu.

Theorem Banach_Zarecki_converse (f : R -> R) :
  abs_cont a b f ->
  [/\ {within `[a, b], continuous f},
  bounded_variation a b f &
  measurable_lusinN `[a, b] f].
Proof.
have muE : (@lebesgue_measure R) = (wlength idfun)^*%mu by [].
move=> acf.
have cf : {within `[a, b], continuous f}.
  exact: abs_cont_continuous.
have bvf : bounded_variation a b f.
  exact: abs_cont_bounded_variation.
split => //.
have [|ab] := leP b a.
  admit.
(* move to abs_cont_lusinN*)
(* lemma6_converse *)
apply: ene6_converse => //.
move=> X abX cmX.
(* lusinN is not necessary for completed lebesgue measure *)
rewrite muE.
move=> N0.
have [] := @lebesgue_measure_Gdelta_approx _ X.
  by rewrite N0.
move=> A [A0oo NA oA decA mAE].
apply/eqP; rewrite eq_le; apply/andP; split; last exact: outer_measure_ge0.
set TV : R -> \bar R := fun x => total_variation a x f.
apply: (@le_trans _ _ (mu (\bigcap_i ((fine \o TV) @` (A i))))).
(* lemma2 *)
  have mTVfoo : (mu ((fine \o TV) @` X) < +oo)%E.
    apply: (@le_lt_trans _ _ (mu `[(fine \o TV) a, (fine \o TV) b])).
      apply: le_outer_measure.
      apply: (@subset_trans _ ((fine \o TV) @` `[a, b])).
        exact: image_subset.
      apply: continuous_nondecreasing_image_itvcc.
      - exact: ltW.
      - exact: total_variation_continuous.
      move=> x y xab yab xy.
      rewrite -lee_fin !fineK.
      - move: xab; rewrite in_itv/= => /andP[ax xb].
        apply/bounded_variationP => //.
        exact: bounded_variationl bvf.
      - move: yab; rewrite in_itv/= => /andP[ay yb].
        apply/bounded_variationP => //.
        exact: bounded_variationl bvf.
      exact: total_variation_nondecreasing xab yab xy.
    rewrite lebesgue_measure_itv => //=.
    by case: ifPn => //; rewrite -EFinB ltry.
  rewrite (_: mue = mu)//.
  apply: le_outer_measure => y [x Xx <-] n _.
  exists x => //.
  exact: NA.
admit.
Admitted.

End BZ_converse.
