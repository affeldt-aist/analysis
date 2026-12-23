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
From mathcomp Require Import bz_analysis_extra.
From mathcomp Require Import absolute_continuity variation_extra.
From mathcomp Require Import banach_zarecki_lemma2.
From mathcomp Require Import banach_zarecki_lemma3 banach_zarecki_lemma5.
From mathcomp Require Import banach_zarecki_lemma4 (* for contiguous intervals *).
From mathcomp Require Import mesh oscillation contiguous.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Import MeasurableR.

(* TODO: move *)
Section interval_lemmas.

Local Open Scope order_scope.

Context d {T : orderType d}.
Implicit Type (i : interval T).

Let neitv_eq_lteifl (bl br : bool) (l r l' r' : T) :
  let I  := Interval (BSide bl l) (BSide br r) in
  let I' := Interval (BSide bl l') (BSide br r') in
  neitv I ->
  [set` I] = [set` I'] ->
 (l' < l ?<= if bl) = bl.
Proof.
move=> I I' neI.
move/set_itvP => IE.
have := IE l; rewrite !in_itv/= lteifxx.
move/neitv_lt_bnd : (neI); rewrite /I /I'/=.
rewrite lteBSide.
have blNbrNbr : bl && ~~ br ==> ~~ br by apply/implyP => /andP[].
move/(lteif_imply blNbrNbr) ->; rewrite andbT.
have -> : l < r' ?<= if ~~ br.
  have/set0P[x /= /[dup]] := neI.
  rewrite {2}IE /I /I' !in_itv/= => /andP[+ _] /andP[_ +].
  by move/lteif_trans => H; move/H; apply: lteif_imply.
by rewrite andbT.
Qed.

Let neitv_eq_lteifr (bl br : bool) (l r l' r' : T) :
  let I  := Interval (BSide bl l) (BSide br r) in
  let I' := Interval (BSide bl l') (BSide br r') in
  neitv I ->
  [set` I] = [set` I'] ->
 (r' < r ?<= if br) = br.
Proof.
move=> I I' neI; move/set_itvP => IE.
have := IE r; rewrite !in_itv/= lteifxx.
move/neitv_lt_bnd : (neI); rewrite /I /I'/=.
rewrite lteBSide.
rewrite lteif_andb => /andP[-> /= lrNbr].
have -> /= : l' < r ?<= if bl.
  have/set0P[x /= /[dup]] := neI.
  rewrite {1}IE /I /I' !in_itv/= => /andP[+ _] /andP[_ +].
  move/lteif_trans => H; move/H; apply/lteif_imply.
  by apply/implyP => /andP[].
by rewrite lteifNE; move/negb_inj/esym.
Qed.

Lemma set_itv_inj (bl br : bool) (l r l' r' : T) :
  let I  := Interval (BSide bl l) (BSide br r) in
  let I' := Interval (BSide bl l') (BSide br r') in
  neitv I ->
  [set` I] = [set` I'] ->
  l = l' /\ r = r'.
Proof.
move=> I I' neI IE.
have neI' : neitv I'.
  move/set_itvP : IE => ie.
  move/set0P: neI => [x Ix].
  by apply/set0P; exists x; rewrite/= -ie.
have/esym I'E := IE.
split; apply/eqP.
  have : (l' < l ?<= if bl) = bl by exact: (neitv_eq_lteifl neI IE).
  have : (l < l' ?<= if bl) = bl by exact: (neitv_eq_lteifl neI' I'E).
  case: bl I I' IE neI I'E neI' => //= _ _ _ _ _ _.
    by move=> ll' l'l; rewrite eq_le; apply/andP; split.
  move/negP/negP; rewrite -leNgt => l'l.
  move/negP/negP; rewrite -leNgt => ll'.
  by rewrite eq_le; apply/andP; split.
have : (r' < r ?<= if br) = br by exact: (neitv_eq_lteifr neI IE).
have : (r < r' ?<= if br) = br by exact: (neitv_eq_lteifr neI' I'E).
case: br I I' IE neI I'E neI' => //= _ _ _ _ _ _.
  by move=> rr' r'r; rewrite eq_le; apply/andP; split.
move/negP/negP; rewrite -leNgt => l'l.
move/negP/negP; rewrite -leNgt => ll'.
by rewrite eq_le; apply/andP; split.
Qed.

End interval_lemmas.

Section lemmas.
Context {R : realType}.

Lemma limit_point0 : (limit_point set0 = set0 :> set R).
Proof.
rewrite eqEsubset; split => // x /limit_pointP => -[u []].
rewrite subset0 => u0.
have : range u (u 0) by exists 0.
by rewrite u0.
Qed.

Lemma isolated1 (a : R) : isolated [set a] = [set a].
Proof.
rewrite eqEsubset; split.
  move=> x[].
  by rewrite in_set1 => /eqP -> => _.
rewrite sub1set inE.
split; first by rewrite inE.
exists (ball a 1).
  exact: nbhsx_ballx.
rewrite setI1 ifT//.
by rewrite inE /ball/= subrr normr0.
Qed.

Lemma le_bounded_variation (a b : R) f : b <= a -> bounded_variation a b f.
Proof.
rewrite le_eqVlt => /predU1P[->|ba].
  exact: bounded_variationxx.
exists (variation a b f [:: a]).
move=> /= r [s].
move/itv_partition_le.
by rewrite leNgt ba.
Qed.

Lemma perfect_set_itvcc (a b : R) :
  a != b <-> perfect_set `[a, b].
Proof.
split.
  rewrite neq_lt => /orP[|ba]; last first.
    rewrite set_itv_ge ?bnd_simp -?ltNge//.
    split.
      exact: closed0.
    exact: limit_point0.
  move=> ab; split; first exact: itv_closed.
  rewrite eqEsubset; split.
    move=> x.
    move/limit_pointP => [u [uab uneqx ux]].
    rewrite/= in_itv/=; apply/andP; split.
      apply: (cvgr_to_ge ux).
      apply/nearW => n.
      have : range u (u n) by exists n.
      by move/(uab (u n)); rewrite/= in_itv/= => /andP[].
    apply: (cvgr_to_le ux).
    apply/nearW => n.
    have : range u (u n) by exists n.
    by move/(uab (u n)); rewrite/= in_itv/= => /andP[].
  move=> x/=; rewrite in_itv/= => /andP[ax xb].
  move: ax xb ab.
  rewrite le_eqVlt => /predU1P[<-|ax].
    move=> _ ab.
    apply/limit_pointP.
    exists (fun n => (a + (b - a) / n.+1%:R)); split.
    - move=> _/= [n _ <-].
      rewrite in_itv/=; apply/andP; split.
        by rewrite lerDl mulr_ge0// subr_ge0 ltW.
      apply: (@le_trans _ _ (a + (b - a) / 1%:R)).
        rewrite lerD2l.
        rewrite ler_pM2l ?subr_gt0//.
        rewrite lef_pV2 ?posrE//.
        by rewrite ler_nat.
      by rewrite divr1 subrKC.
    - move=> n.
      rewrite neq_lt; apply/orP; right.
      by rewrite ltrDl mulr_gt0// subr_gt0.
    rewrite -{3}(addr0 a).
    apply: cvgD => //.
    rewrite -(mulr0 (b - a)).
    apply: cvgMl_tmp.
    apply: cvgryV.
    rewrite cvg_shiftS.
    exact: cvgr_idn.
  move=> xb ab.
  apply/limit_pointP.
  exists (fun n => (x - (x - a) / n.+1%:R)); split.
  - move=> _/= [n _ <-].
    rewrite in_itv/=; apply/andP; split.
      apply: (@le_trans _ _ (x - (x - a) / 1%:R)).
        by rewrite divr1 opprB subrKC.
      rewrite lerD2l lerN2.
      rewrite ler_pM2l ?subr_gt0//.
      rewrite lef_pV2 ?posrE//.
      by rewrite ler_nat.
    by rewrite lerBlDr ler_wpDr// mulr_ge0// subr_ge0 ltW.
  - move=> n.
    rewrite neq_lt; apply/orP; left.
    by rewrite ltrBlDr ltrDl mulr_gt0// subr_gt0.
  rewrite -{3}(addr0 x).
  apply: cvgD => //.
  rewrite -oppr0; apply: cvgN.
  rewrite -(mulr0 (x - a)).
  apply: cvgMl_tmp.
  apply: cvgryV.
  rewrite cvg_shiftS.
  exact: cvgr_idn.
move=> pab; apply/negP => /eqP ab.
  have/perfectP[_] := pab.
  rewrite ab set_itvE.
  by rewrite isolated1 eqEsubset => -[+ _] => /(_ b)/=; apply.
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
    have := @measure_image_Gdelta_bigcap R a b H ab _ G.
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

Lemma bounded_compact_closure (A : set R) :
  A !=set0 -> bounded_set A -> compact (closure A).
Proof.
move=> A0.
rewrite Rbounded_setE => -[lbA ubA].
rewrite Rcompact_boundE; split.
- exact: closed_closure.
- by rewrite -(image_id A); apply: closure_has_ubound => //; rewrite image_id.
by rewrite -(image_id A); apply: closure_has_lbound => //; rewrite image_id.
Qed.

Lemma bounded_itv_closure_itv (I : interval R) :
  neitv I ->
  bounded_set [set` I] ->
 exists l r : R, (l < r ?<= if itv_is_cc I) /\
           closure [set` I] = `[l, r]%classic.
Proof.
move=> neI bndI.
set l := inf (closure [set` I]).
set r := sup (closure [set` I]).
have cIE : closure [set` I] = `[l, r]%classic.
  rewrite -compact_Rhull.
  - apply: bounded_compact_closure => //.
    exact/set0P.
  - by apply/set0P/negP => /eqP/closure_eq0/eqP; apply/negP.
  apply/is_intervalP.
  apply/connected_intervalP.
  apply: connected_closure.
  apply/connected_intervalP.
  by exact: interval_is_interval.
exists l, r; split => //.
case: I l r neI cIE bndI.
case; [case=> l|case]; (case; [case=> r|case]) => //= l' r' neI.
- move/neitvP : (neI); rewrite/= bnd_simp.
  move=> lr.
  rewrite itv_closureE//.
  have necI : neitv `[l, r].
    by apply/neitvP => //=; rewrite bnd_simp ltW.
  by move/(set_itv_inj necI) => [<- <-].
- move/neitvP : (neI); rewrite/= bnd_simp.
  move=> lr.
  rewrite itv_closureE//.
  by move/(set_itv_inj neI) => [<- <-].
- by move/neitvP : (neI).
- suff : ~ bounded_set `[l, +oo[%classic by [].
  rewrite set_itvE.
  rewrite Rbounded_setE/=; apply/not_andP; right.
  move=> [x].
  rewrite /ubound/=.
  apply/existsNP; exists (`|l| + (`|x| + 1)).
  apply/not_implyP; split => //.
    by rewrite ler_wpDr ?ler_norm.
  apply/negP; rewrite -ltNge.
  apply: ltr_wpDl => //.
  apply: (@le_lt_trans _ _ `|x|).
    exact: ler_norm.
  by rewrite ltr_pwDr.
- move/neitvP : (neI); rewrite/= bnd_simp.
  move=> lr.
  rewrite itv_closureE//.
  have {}neI : neitv `[l, r] by apply/neitvP; rewrite /= bnd_simp ltW.
  by move/(set_itv_inj neI) => [<- <-].
- move/neitvP : (neI); rewrite/= bnd_simp.
  move=> lr.
  rewrite itv_closureE//.
  have {}neI : neitv `[l, r] by apply/neitvP; rewrite /= bnd_simp ltW.
  by move/(set_itv_inj neI) => [<- <-].
- by move/neitvP : neI.
- suff : ~ bounded_set `]l, +oo[%classic by [].
  rewrite set_itvE.
  rewrite Rbounded_setE/=; apply/not_andP; right.
  move=> [x].
  rewrite /ubound/=.
  apply/existsNP; exists (`|l| + (`|x| + 1)).
  apply/not_implyP; split => //.
    rewrite addrCA ltr_wpDl ?normr_ge0//.
    apply: (@le_lt_trans _ _ `|l|).
      exact: ler_norm.
    by rewrite ltr_pwDr.
  apply/negP; rewrite -ltNge.
  apply: ltr_wpDl => //.
  apply: (@le_lt_trans _ _ `|x|).
    exact: ler_norm.
  by rewrite ltr_pwDr.
- suff : ~ bounded_set `]-oo, r[%classic by [].
  rewrite set_itvE.
  rewrite Rbounded_setE/=; apply/not_andP; left.
  move=> [x].
  rewrite /lbound/=.
  apply/existsNP; exists (- `|r| - (`|x| + 1)).
  apply/not_implyP; split => //.
    rewrite ltr_nwDr ?normr_ge0//.
    by rewrite lerNl -normrN ler_norm.
  apply/negP; rewrite -ltNge.
  apply: ltr_wnDl => //.
  rewrite ltrNl.
  apply: (@le_lt_trans _ _ `|x|).
    by rewrite -normrN; apply: ler_norm.
  by rewrite ltr_pwDr.
- suff : ~ bounded_set `]-oo, r]%classic by [].
  rewrite set_itvE.
  rewrite Rbounded_setE/=; apply/not_andP; left.
  move=> [x].
  rewrite /lbound/=.
  apply/existsNP; exists (- `|r| - (`|x| + 1)).
  apply/not_implyP; split => //.
    rewrite ler_wnDr ?normr_ge0//.
    by rewrite lerNl -normrN ler_norm.
  apply/negP; rewrite -ltNge.
  apply: ltr_wnDl => //.
  rewrite ltrNl.
  apply: (@le_lt_trans _ _ `|x|).
    by rewrite -normrN; apply: ler_norm.
  by rewrite ltr_pwDr.
- by move/neitvP : neI.
- rewrite set_itvE.
  suff : ~ bounded_set [set: R] by [].
  rewrite Rbounded_setE/=; apply/not_andP; right.
  move=> [x].
  apply/existsNP; exists (x + 1) => //.
  apply/not_implyP; split => //.
  apply/negP; rewrite -ltNge.
  by rewrite ltrDl.
- by move/neitvP : neI.
- by move/neitvP : neI.
- by move/neitvP : neI.
- by move/neitvP : neI.
Qed.

Lemma abs_cont_oscillation (f : R -> R) :
  abs_cont a b f ->
  (forall e : {posnum R}, exists d : {posnum R},
   forall (n : nat) (I : nat -> interval R),
  [/\ forall i : nat, (i < n)%N -> [set` I i] `<=` `[a, b],
     trivIset `I_n (fun i => [set` I i]) &
     (\sum_(k < n)
    (ereal_of_itv_bound (I k).2 - ereal_of_itv_bound (I k).1) < d%:num%:E)%E] ->
     (\sum_(k < n) oscillation f [set` I k] < e%:num%:E)%E).
Proof.
move=> acf e.
have [d acfe] := acf e.
exists d => n I [Iab trivIsetI Id].
wlog neI : I  Iab trivIsetI Id / (forall i, (i < n)%N -> neitv (I i)).
  move=> H.
  set supp := [set i | (i < n)%N /\ neitv (I i)].
  have : (supp #<= `I_n)%card.
    by apply: subset_card_le => i [].
  admit.
(*
under eq_bigr => /= i _.
  rewrite -oscillation_closure.
    apply: (@continuous_subspaceW _ _ _ `[a, b]).
      rewrite (closure_id `[a, b]).1; first exact: itv_closed.
      apply: closureS.
      exact: (Iab i).
    exact: abs_cont_continuous.
  rewrite /oscillation; case: ifP.
    move/eqP/closure_eq0.
    move/(Iab i).
    apply/negP; move/eqP.
    move/closure_eq0.
    move/eqP.
    apply/negP.
    exact: (Iab i).
  over.
*)
have : forall i : 'I_n, exists x : R, [/\ x \in closure [set` I i] &
                      ereal_sup ((EFin \o f) @` [set` I i]) = (f x)%:E].
  move=> i.
  have iltn : (i < n)%N by [].
  have : bounded_set [set` I i].
    rewrite /=.
    apply: (boundedS _ _ _ _ id (Iab i iltn)).
    apply: compact_bounded.
    exact: segment_compact.
  move/(bounded_itv_closure_itv (neI i iltn)) => [l [r [lr clr]]].
  have []/= := @compact_EVT_max _ _ f (closure [set` I i]).
  - apply/set0P/negP.
    move/eqP => /closure_eq0.
    move/eqP; apply/negP.
    exact: neI.
  - rewrite clr.
    exact: segment_compact.
  - have : closure [set` I i] `<=` `[a, b].
      rewrite (closure_id `[a, b]%classic).1; first exact: itv_closed.
      apply: closureS.
      exact: Iab.
    move/(@continuous_subspaceW _ _ _ _ f); apply.
    exact: abs_cont_continuous.
  move=> xM xMIi maxxM.
  exists xM; split => //.
  apply/eqP; rewrite eq_le; apply/andP; split.
    apply/ge_ereal_sup => _ [x Iix <-].
    rewrite lee_fin.
    apply: maxxM.
    rewrite inE.
    exact: subset_closure.
  have := xMIi.
  have [|] := eqVneq l r.
    admit.
  move/(perfect_set_itvcc l r).1.
  rewrite -clr => /perfectP[_ pclI0].
  rewrite inE closure_isolated_limit_point.
  admit.
have : forall i, exists x, x \in closure [set` I i] /\
   ereal_sup ((EFin \o f) @` [set` I i]) = (f x)%:E.
  admit.
move/choice => [xM /all_and2 [xMI xME]].
have : forall i, exists x, x \in closure [set` I i] /\
    ereal_inf ((EFin \o f) @` [set` I i]) = (f x)%:E.
  admit.
move/choice => [xm /all_and2 [xmI xmE]].
have/= := acfe n (fun i => (xM i, xm i)).
Admitted.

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
move=> Z abZ mZ Z0.
apply/eqP; rewrite -measure_le0/=.
have : e%:E @[e --> (@GRing.zero R)^'+] --> 0%E.
  exact: cvg_at_right_filter.
move/cvge_to_ge; apply.
near=> e.
have e0 : 0 < e by [].
have [d /= acfe] := abs_cont_oscillation acf (PosNum e0).
have d20 : 0 < 2 * d%:num by [].
have [A' [oA' ZA' A'Z2d]] := outer_measure_open_le Z d20.
set A := A' `&` `]a, b[%classic.
have oA : open A by exact: openI.
have AZ : Z `\` [set a; b] `<=` A.
  rewrite subsetI; split.
    apply: subset_trans ZA'.
    exact: subDsetl.
  rewrite -(setDitv1r _ _ false) -(setDitv1l _ _ true) setDDl.
  exact: setSD.
have fab0 : mu (f @` [set a; b]) = 0.
  rewrite image_setU !image_set1.
  apply: countable_lebesgue_measure0.
  rewrite -bigcup2E.
  by apply: bigcup_countable => // i _/=; case: ifP => //; case: ifP.
apply: (@le_trans _ _ (mu (f @` (Z `\` [set a; b])))).
  apply: (@le_trans _ _ (mu (f @` Z `\` f @` [set a; b]))).
    apply: (le_trans (le_outer_measureIC mu (f @` [set a; b]) (f @` Z))).
    rewrite setDE geeDr//.
    apply: (le_trans (le_outer_measure mu _ (f @` [set a; b]) _)).
      exact: subIsetr.
    by rewrite (measure_le0 mu); apply/eqP.
  apply: le_outer_measure.
  move=> x/= [[z Zz <-] /exists2P/forallNP /(_ z)].
  rewrite andC -implypN => /(_ erefl) nabz.
  by exists z.
apply: (@le_trans _ _ (mu (f @` A))).
  apply: le_outer_measure.
  exact: image_subset.
set Acomp := fun i => (open_disjoint_itv oA i `&` `]a, b[).
set supp := [set i | Acomp i != set0].
have [|] := pselect (finite_set supp).
  move/finite_setP => [n]; rewrite card_eq_sym => /card_set_bijP => -[/= idx].
  move=> /[dup]idx_bij [idx_fun idx_inj idx_surj].
  apply/ltW/(@le_lt_trans _ _ (\sum_(k < n) oscillation f (Acomp (idx k)))%E).
    admit.
  under eq_bigr.
    move=> i _.
    rewrite -(@RhullK _ (Acomp (idx i))).
      rewrite inE.
      rewrite /Acomp.
      have/is_intervalP -> := (@open_disjoint_itv_is_interval _ _ oA (idx i)).
      have/is_intervalP -> := @interval_is_interval _ `]a, b[ .
      rewrite -set_itvI.
      exact: interval_is_interval.
     over.
  apply: (acfe n (fun i => Rhull (Acomp (idx i)))).
    admit.
(* apply: (acfe _ (fun i => (Rhull (Acomp i)))) *)
(*
have suppE : A = \bigcup_(i in supp) Acomp i.
  rewrite (open_disjoint_itv_bigcup oA).
  rewrite (bigcupID supp) !setTI.
  rewrite [X in _ `|` X]bigcup0 ?setU0//.
  move=> i; rewrite /=.
  by move/asboolPn/asboolP/negP/negPn/eqP.
rewrite suppE.
rewrite image_bigcup.
rewrite -(setTI (bigcup _ _)).
rewrite muE.
rewrite bigcup_mkcond.
apply: (le_trans (outer_measure_bigcup_lim mu (fun n => _) setT)) => /=.
apply: lime_le.
  apply: ereal_nondecreasing_is_cvgn.
  apply/nondecreasing_seqP => n.
  by rewrite big_nat_recr//= leeDl.
near=> n.
under eq_bigr do rewrite setTI.
rewrite big_mkord.
have mksetK i : [set` Acomp i] = Acomp i.
  by rewrite eqEsubset; split => // x/= ; rewrite inE.
apply: (@le_trans _ _ (\sum_(k < n) oscillation f (if (k : nat) \in supp then
Acomp k else set0))%R).
  apply: lee_sum => /= i _.
  rewrite -muE.
  have := (measure_le_oscillation f [set` Acomp i]).
  case: ifP => _.
    by rewrite mksetK.
  by move=> _; rewrite measure0 oscillation_ge0.
apply: ltW.
under eq_bigr => i _.
  rewrite -(@RhullK _ (if _ then _ else _)).
    by case: ifP => // _; rewrite inE//; apply: open_disjoint_itv_is_interval.
  over.
apply: (acfe n (fun i => Rhull (if _ then _ else _))); split.
- move=> i iltn; split.
    apply/set0P.
  (* ! *)
  admit.
- case: ifP => _; rewrite RhullK ?inE//.
    exact: open_disjoint_itv_is_interval.
  (* ! *)
  admit.
*)
Admitted.

End BZ_converse.
