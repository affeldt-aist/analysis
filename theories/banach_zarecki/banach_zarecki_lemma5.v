From HB Require Import structures.
From mathcomp Require Import boot order interval_inference ssralg ssrnum.
From mathcomp Require Import ssrint interval archimedean.
From mathcomp Require Import unstable.
From mathcomp Require Import boolp contra classical_sets functions.
From mathcomp Require Import reals ereal topology normedtype derive.
From mathcomp Require Import sequences measure numfun realfun.
From mathcomp Require Import bz_mathcomp_extra.
From mathcomp Require Import bz_analysis_extra merge_extra mesh
  variation_extra oscillation.

(* only for right_continuous and right_continuousW *)
From mathcomp Require Import lebesgue_measure.

(**md**************************************************************************)
(* # Banach–Zarecki Theorem (lemma 5)                                         *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(* if the new point falls into the interval between x_k and x_{k+1}, the
  increase in the sum V due to this point is not greater than twice the
  oscillation w_k of the function f(x) on the segment [x_k, x_{k+1}] *)
Section twice.
Context {R : realType}.
Implicit Types (a b : R) (f : R -> R) (s : seq R) (x : R).

(* TODO: not used *)
Lemma itvcc_max_sup a b f : a <= b ->
  {within `[a, b], continuous f} ->
  forall c, c \in `[a, b] ->
   (f c = sup (f @` `[a, b]) <-> (forall x, x \in `[a, b] -> f x <= f c)).
Proof.
move=> ab cf c cab; split => H.
- have [d dab dmax] := EVT_max ab cf.
  move=> x /dmax.
  move/le_trans; apply.
  rewrite H.
  apply: ub_le_sup; last by exists d.
  exists (f d) => _/=[y yab <-].
  exact: dmax.
- apply/eqP; rewrite eq_le; apply/andP; split.
    apply: ub_le_sup => //.
    by exists (f c) => _/=[? ? <-]; exact: H.
  apply: ge_sup; first by exists (f c).
  move=> _/=[? ? <-]; exact: H.
Qed.

End twice.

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

Section ene5.
Context {R : realType} (a b : R) (f : R -> R).
Hypothesis (ab : a < b).
Hypothesis cf : {within `[a, b], continuous f}.
Implicit Types (s : seq R) (x : R).

Lemma le_sorted_lt_sorted_undup (s : seq R) :
  sorted <=%R s -> sorted <%R (undup s).
Proof.
move=> ss.
rewrite lt_sorted_uniq_le; apply/andP; split; first exact: undup_uniq.
apply: undup_sorted => //.
exact: le_trans.
Qed.

Lemma mesh_variation (A : R) :
  (0 <= A%:E < total_variation a b f)%E ->
  exists2 delta, 0 < delta &
    (forall p, itv_partition a b p -> mesh a p < delta ->
      A < variation a b f p).
Proof.
rewrite lee_fin => /andP[A0].
move/ereal_sup_gt => [_ /=[Vstar [xstar dxstar vVstar] <-]].
rewrite lte_fin => AVstar.
have /unif_continuousP/= : @unif_continuous (subspace `[a, b]) R f.
  by apply/heine_cantor_subspace => //; exact: segment_compact.
pose m := size xstar.
have mE : m = size xstar by [].
pose eps := (Vstar - A) / (4 * m)%:R.
have epsE : eps = (Vstar - A) / (4 * m)%:R by [].
have eps0 : 0 < eps.
  rewrite divr_gt0//; first by rewrite subr_gt0.
  rewrite natrM mulr_gt0// ltr0n mE.
  exact: (itv_partitionNnil ab dxstar).
move/(_ _ eps0) => [d d0 unifcf].
exists d => // sI dsI abpd. (* NB: sI is (I) in Natanson *)
apply: (@lt_le_trans _ _ ((Vstar + A) / 2)).
  rewrite ltr_pdivlMr//.
  rewrite -ltrBlDr -{2}(mulr1 A) -mulrBr.
  by rewrite -{2}(mulr1n 1) -natrB// subSnn mulr1.
pose V0 : R := variation a b f (merge <%R sI xstar).
have sxstar : sorted <=%R xstar by have [/path_sorted/sorted_ltW] := dxstar.
have ssI : sorted <=%R sI by have [/path_sorted/sorted_ltW] := dsI.
apply: (@le_trans _ _ (V0 - (Vstar - A) / 2)).
  rewrite [leRHS](_ : _ = V0 - Vstar + (Vstar + A) / 2).
    rewrite -[in LHS](@subrK _ Vstar V0) -(addrA (V0 - Vstar)); congr +%R.
    rewrite -mulNr opprD opprK 2!mulrDl addrA; congr +%R.
    rewrite -{1}(@mulfK _ 2 _ Vstar)// mulrDr mulr1.
    by rewrite mulrDl mulNr addrK.
  rewrite lerDr subr_ge0 -vVstar.
  rewrite sorted_variation_subseq//.
    by rewrite merge_ltEle// merge_sorted//; exact: le_total.
  rewrite (subseq_merger _ lt_trans)//.
  exact: itv_partition_sorted dxstar.
rewrite lerBlDr -lee_fin EFinD.
have sltxstar : sorted <%R xstar by have [/path_sorted] := dxstar.
have V0E : V0 = variation a b f (merge <%R sI xstar) by [].
(* NB: not a genuine induction because we do not use the inductive hypothesis generated *)
elim/last_ind : xstar dxstar vVstar m mE eps epsE eps0 unifcf V0 sxstar V0E sltxstar.
  by move/(itv_partitionNnil ab).
move=> xstar0 xstar1 _.
pose X' := rcons xstar0 xstar1.
have X'E : X' = rcons xstar0 xstar1 by [].
move=> dxstar vVstar m mE eps epsE eps0 unifcf V0 sleX' V0E sltxstar.
have xstar0ab x : x \in xstar0 -> x \in `]a, b[.
  by move=> ?; exact: (itv_partition_head_in_itv dxstar).
have sxstar0 : sorted <%R xstar0.
  by have[/= + _] := dxstar; rewrite rcons_path => /andP[/path_sorted].
have xstar1E : xstar1 = b by have [_] := dxstar; rewrite last_rcons => /eqP ->.
rewrite V0E.
have [_ /eqP pb] := dsI.
(* TODO: this step looks a bit long for what it is *)
rewrite [X in (X%:E <= _)%E](_ : _ = variation a b f (merge <%R sI xstar0)).
  rewrite variation_undup//.
  - rewrite merge_ltEle//.
    apply: merge_path; first exact: le_total.
    + by have [/path_ltW] := dsI.
    + by have [/path_ltW] := dxstar.
  - rewrite (@itv_partition_last_merge _ _ b)//.
      exact: ltW.
    move=> x; rewrite mem_rcons inE => /predU1P[->|].
      by rewrite xstar1E !in_itv/= lexx andbT.
    by move/xstar0ab; exact: subset_itv_oo_oc.
  rewrite [RHS]variation_undup//.
  - rewrite merge_ltEle//; first exact: sorted_ltW.
    apply: merge_path; first exact: le_total.
    + by have [/path_ltW] := dsI.
    + have [/path_ltW] := dxstar.
      by rewrite rcons_path => /andP[].
  - rewrite (@itv_partition_last_merge _ _  _ (ltW ab))//.
    by move=> x /xstar0ab; exact: subset_itv_oo_oc.
  congr (variation a b f).
  apply: lt_sorted_eq => //.
  - apply: le_sorted_lt_sorted_undup.
    rewrite merge_ltEle//.
    by apply: merge_sorted => //; exact: le_total.
  - apply: le_sorted_lt_sorted_undup.
    have ? : sorted <=%R xstar0.
      by have := sleX'; rewrite le_sorted_rconsE => /andP[].
    rewrite merge_ltEle//.
    by apply: merge_sorted => //; exact: le_total.
  have sltsI : sorted <%R sI by exact: itv_partition_sorted dsI.
  rewrite -2?merge_filter_undup//.
  rewrite filter_rcons ifN//.
  rewrite negbK.
  have [_ /eqP] := dxstar; rewrite last_rcons => ->.
  exact: last_mem_itv_partition dsI ab.
have := @variation_merge _ f a b ab sI xstar0 cf dsI sxstar0 xstar0ab.
move/le_trans; apply; apply: leeD2l.
case: xstar0 mE X' X'E dxstar vVstar sleX' V0E sltxstar xstar0ab sxstar0 => //=.
  by move=> _ _ _ _ _ _ _ _; rewrite 2!mul0e lee_fin divr_ge0// subr_ge0 ltW.
move=> X'00 X'01 mE X' X'E partX' X'V' sleX' V0E sorted_X' X'0ab sX'0.
rewrite -lee_pdivlMl.
  by rewrite mulr_gt0.
rewrite (_ : (Vstar - A) / 2 = (m%:R * 2) * eps).
  rewrite epsE.
  rewrite (_ : 4 = 2 * 2)%N//.
  rewrite mulnAC 2!natrM.
  rewrite 2!invfM 2!mulrA.
  congr *%R.
  rewrite mulrA.
  rewrite -(mulrA m%:R 2).
  rewrite -(mulrA m%:R (2 * (Vstar - A))).
  rewrite mulrC.
  rewrite (mulrA m%:R^-1).
  rewrite mulVf ?mul1r.
    by rewrite gt_eqF// ltr0n mE.
  by rewrite mulrAC divff// mul1r.
rewrite /omega_max.
rewrite big_nat_cond.
apply: bigmax_le; first by rewrite leNye.
move=> n.
rewrite leq0n/= andbT => np.
rewrite /oscillation/=.
rewrite -image_comp.
have : compact (f @` `[(a :: sI)`_n, sI`_n]).
  apply: continuous_compact; last exact: segment_compact.
  apply: continuous_subspaceW cf.
  apply: subset_itv; rewrite bnd_simp//.
    case: n => //= ? in np *.
    rewrite (set_nth_default b 0) ?(leq_trans _ np)//.
    exact/ltW/(itv_partition_gt_lb _ dsI).
  exact: (itv_partition_le_ub _ dsI).
rewrite Rcompact_boundE/= => -[cimg ubimg lbimg].
have nonempty_img : [set f x | x in `[(a :: sI)`_n, sI`_n]] !=set0.
  exists (f ((a :: sI)`_n)),  ((a :: sI)`_n) => //=.
  rewrite boundl_in_itv/= bnd_simp.
  apply/ltW/pathP => //.
  by have [] := dsI.
rewrite ereal_sup_EFin// ereal_inf_EFin//.
rewrite ifN.
  move/set0P : nonempty_img; apply: contra_neq => ->.
  by rewrite image_set0.
rewrite -EFinB lee_fin.
have : forall x y, x \in `[(a :: sI)`_n, sI`_n] ->
    y \in `[(a :: sI)`_n, sI`_n] -> `|f x - f y| < eps.
  move=> x y Hx Hy.
  have @x' : subspace `[a, b] by exact: x.
  have @y' : subspace `[a, b] by exact: y.
  have := unifcf (x', y').
  rewrite /=/ball/=.
  apply.
  rewrite /subspace_ball.
  rewrite ifT.
    rewrite inE/=.
    apply: subset_itv Hx; rewrite bnd_simp.
      case: n cimg ubimg lbimg nonempty_img Hy => //=n _ _ _ _ _ in np *.
      rewrite (set_nth_default b 0) ?(leq_trans _ np)//.
      exact/ltW/(itv_partition_gt_lb _ dsI).
    exact: (itv_partition_le_ub _ dsI).
  rewrite /=; split.
    apply: subset_itv Hy; rewrite bnd_simp.
      case: n cimg ubimg lbimg nonempty_img Hx => //=n _ _ _ _ _ in np *.
      rewrite (set_nth_default b 0) ?(leq_trans _ np)//.
      exact/ltW/(itv_partition_gt_lb _ dsI).
    exact: (itv_partition_le_ub _ dsI).
  rewrite /ball/=.
  apply: (@le_lt_trans _ _ `|sI`_n - (a :: sI)`_n|).
    rewrite [in leRHS]distrC.
    exact: mem_interval_le.
  apply: le_lt_trans abpd.
  apply: (@le_trans _ _ (\big[maxr/0]_(0 <= i < size sI)
      `|sI`_i - (a :: sI)`_i|)); last first.
    by rewrite /mesh/= -bigmaxr_morph.
  apply: (le_bigmax_seq _ _ _ (fun=> _)) => //.
  by rewrite mem_index_iota leq0n.
move=> H.
rewrite lerBlDl; apply: ge_sup => //.
move=> _/= [x px <-].
rewrite -lerBlDr.
apply: lb_le_inf => // _/=[x' px' <-].
rewrite lerBlDr -lerBlDl.
apply: (@le_trans _ _ `|f x - f x'|); first exact: ler_norm.
rewrite 2!mulrA -[leLHS]mul1r.
  apply: ler_pM => //.
  rewrite -mulrA mulrC.
  rewrite -mulf_div divff// mulr1.
  rewrite ler_pdivlMr// mul1r mE.
  by rewrite ler_nat size_rcons.
exact/ltW/H.
Qed.

(*Definition variations_with_max a b f l : set R :=
   [set r| exists s, [/\ r = variation a b f s,
 itv_partition a b s & (mesh a s <= l)%R]].*)

Local Definition lambda_partition (a b : R) (lambda : R) :=
  let n := `|ceil ((b - a) / lambda)|%N in
  [seq (a + (b - a) * i.+1%:R / n%:R) | i <- iota 0 n].

(*Definition variations_with_restr a b f l : set R :=
   [set r| exists s, [/\ r = variation a b f s,
 itv_partition a b s & (l <= mesh a s)%R]].*)

Lemma ene5 (l : R^nat) (s : (seq R)^nat) :
  (forall n, itv_partition a b (s n)) ->
  (forall n, mesh a (s n) <= l n) ->
  l i @[i --> \oo] --> 0 ->
  (variation a b f (s n))%:E @[n --> \oo] --> total_variation a b f.
Proof.
move=> pabx xl lcvg0.
have vletv n : ((variation a b f (s n))%:E <= total_variation a b f)%E.
  apply: le_ereal_sup_tmp.
  exists (variation a b f (s n))%:E => //=.
  exists (variation a b f (s n))=> //.
  by exists (s n).
have := total_variation_ge0 f (ltW ab).
rewrite le_eqVlt => /predU1P[tvf0|tvfgt0].
  apply: cvg_near_cst; apply: nearW => n.
  apply/eqP; rewrite eq_le; apply/andP; split => //.
  by rewrite -tvf0; exact: variation_ge0.
have [tvfoo|] := eqVneq (total_variation a b f) +oo%E.
  rewrite tvfoo.
  move=> /= U; rewrite /nbhs/= => -[A [_ HA]].
  have [A0|A0] := ltP A 0.
    exists 0%N => // k/= => _; apply: HA.
    by rewrite (@lt_le_trans _ _ 0%E)// lee_fin variation_ge0.
  have : (0 <= A%:E < total_variation a b f)%E.
    by rewrite lee_fin A0 tvfoo ltry.
  move/mesh_variation => /= [e e0].
  have lne : \forall n \near \oo, l n < e.
    move: lcvg0.
    move/(cvgr_dist_lt _ 0) /(_ e e0).
    under eq_near => n.
      rewrite sub0r normrN ger0_norm.
        by rewrite (le_trans _ (xl _))// mesh_ge0.
      over.
    by [].
  have mxe : \forall n \near \oo, mesh a (s n) < e.
    by apply: filterS lne => n; exact: le_lt_trans.
  move=> abA.
  apply: filterS mxe => n /abA - /(_ (pabx n)).
  by rewrite -lte_fin => /HA.
rewrite -ltey => tvfltey.
have tvf_fin : total_variation a b f \is a fin_num.
  by rewrite ge0_fin_numE // (total_variation_ge0 _ (ltW ab)).
rewrite -(@fineK _ (total_variation a b f))//; apply/fine_cvgP.
split; first exact: nearW.
apply/cvgrPdist_ltp; near=> e.
have : (0%:E <= (fine (total_variation a b f) - e)%:E < total_variation a b f)%E.
  apply/andP; split; rewrite ?lee_fin.
    rewrite subr_ge0.
    near: e; apply: nbhs_right_le.
    by rewrite fine_gt0// tvfgt0.
  by rewrite EFinB fineK// gte_subl// lte_fin.
move/mesh_variation => [/= d d0 Hd].
near=> n.
rewrite ger0_norm; first by rewrite subr_ge0 -lee_fin !fineK.
rewrite ltrBlDl -ltrBlDr/=.
apply: Hd => //.
apply: (le_lt_trans (xl n)).
near: n.
exact: (cvgr_lt _ lcvg0 _ d0).
Unshelve. all: end_near. Qed.

End ene5.
