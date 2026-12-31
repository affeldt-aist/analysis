From mathcomp Require Import boot order ssralg ssrnum ssrint interval.
From mathcomp Require Import interval_inference archimedean rat.
#[warning="-warn-library-file-internal-analysis"]
From mathcomp Require Import unstable.
From mathcomp Require Import boolp contra classical_sets functions.
From mathcomp Require Import cardinality.
From mathcomp Require Import reals ereal topology normedtype sequences.
From mathcomp Require Import measure real_measure numfun realfun exp.
From mathcomp Require Import derive borel_hierarchy.
From mathcomp Require Import bz_analysis_extra.

(**md**************************************************************************)
(* # Extensions to the theories of the Lebesgue measure                       *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Import MeasurableR.

Section measurable_squeeze.
Context {R : realType}.

Lemma measurable_squeeze_measurable (B A C : set R) :
  measurable A -> measurable C ->
  countable (C `\` A) ->
  A `<=` B -> B `<=` C -> measurable B.
Proof.
move=> mA mC cCA AB BC.
rewrite -(setDUK AB).
apply: measurableU => //.
apply: countable_measurable => //.
apply: sub_countable cCA.
apply: subset_card_le.
exact: setSD.
Qed.

End measurable_squeeze.

Section measure_image.
Context {R : realType}.
Local Notation mu := (@lebesgue_measure R).

Lemma is_itv_dist_le_measure a b (f : R -> R) :
  (a <= b)%R ->
  is_interval (f @` `[a, b]) ->
  (`|f b - f a|%:E <= mu (f @` `[a, b]))%E.
Proof.
move=> ab fab; have [fafb|] := pselect (f a < f b)%R.
- have -> : `|f b - f a|%:E = mu `[f a, f b].
    rewrite lebesgue_measure_itv/= lte_fin fafb -EFinD.
    by move: fafb; rewrite -subr_gt0 => /ltW/normr_idP ->.
  apply: le_outer_measure => /= x/= xfab.
  apply: (fab (f a) (f b)).
  + by exists a => //=; rewrite bound_itvE.
  + by exists b => //=; rewrite bound_itvE.
  + by rewrite !(itvP xfab).
- move/negP; rewrite -leNgt le_eqVlt => /predU1P[-> |].
    by rewrite subrr normr0 measure_ge0.
  rewrite -normrN opprB => fbfa.
  have -> : `|f a - f b|%:E = mu `[f b, f a].
    rewrite lebesgue_measure_itv/= lte_fin fbfa -EFinD.
    by move: fbfa; rewrite -subr_gt0 => /ltW/normr_idP ->.
  apply: le_outer_measure => /= x/= xfba.
  apply: (fab (f b) (f a)).
  + by exists b => //=; rewrite bound_itvE.
  + by exists a => //=; rewrite bound_itvE.
  + by rewrite !(itvP xfba).
Qed.

(* name? *)
(* why "integral" is in name in spite of not using integral *)
(* used in lemma2 *)
(* mk banach_zarecki/lebesgue_measure_extra.v *)
Lemma integral_continuous_nondecreasing_itv (a b : R) (f : R -> R) :
  a <= b ->
  {within `[a, b], continuous f} ->
  {in `]a, b[ &, {homo f : x y / (x <= y)%O}} ->
  mu (f @` `]a, b[) = ((f b)%:E - (f a)%:E)%E.
Proof.
rewrite le_eqVlt => /predU1P[|].
  move=> -> _ _.
  rewrite set_itv_ge.
    by rewrite bnd_simp ltxx.
  by rewrite image_set0 measure0 subee.
move=> ab cf ndf.
have := continuous_nondecreasing_image_itvoo_itv ab cf ndf.
have ndfcc := (continuous_in_nondecreasing_oo_cc ab cf ndf).
move=> [b0 [b1]] ->.
rewrite lebesgue_measure_itv /=.
have: f a <= f b.
  by rewrite ndfcc ?in_itv/= ?lexx ?ltW.
rewrite le_eqVlt.
move/orP; case; rewrite lte_fin; [move/eqP|]; move=> -> //.
by rewrite ltxx -EFinD subrr.
Qed.

Lemma continuous_image_segment (a b : R) (f : R -> R) :
  a <= b ->
  {within `[a, b], continuous f} ->
  exists c d, [/\ c \in `[a, b]%classic, d \in `[a, b]%classic,
     f @` `[a, b] = `[f c, f d]%classic &
    mu (f @` `[a, b]) = (f d - f c)%:E].
Proof.
move=> ab cf.
have ab0 : `[a, b] !=set0 by exists a => /=; rewrite boundl_in_itv.
have cpt_ab : compact `[a, b] by exact: segment_compact.
have [/= c /[dup]cab + minc] := compact_EVT_min ab0 cpt_ab cf.
rewrite inE/= in_itv/= => /andP[ac cb].
have [/= d /[dup]dab + maxd] := compact_EVT_max ab0 cpt_ab cf.
rewrite inE/= in_itv/= => /andP[ad db].
have fcfd : f c <= f d by exact: minc.
have -> : [set f x | x in `[a, b]] = `[f c, f d]%classic.
  rewrite eqEsubset; split => y.
    move=> [x xab <-]/=; rewrite in_itv/=; apply/andP; split.
      by apply: minc; rewrite inE.
    by apply: maxd; rewrite inE.
  move=> yfcfd.
  have le_y : minr (f c) (f d) <= y <= maxr (f c) (f d).
    by rewrite minEle maxEle !ifT//.
  have /orP[cd|dc] := le_total c d.
    have cfcd : {within `[c, d], continuous f}.
      apply: continuous_subspaceW cf.
      by apply: subset_itv; rewrite bnd_simp.
    have [x xcd <-] := IVT cd cfcd le_y.
    exists x => //=.
    by apply: subset_itv xcd; rewrite bnd_simp.
  have cfdc : {within `[d, c], continuous f}.
    apply: continuous_subspaceW cf.
    by apply: subset_itv; rewrite bnd_simp.
  rewrite minC maxC in le_y.
  have [x xcd <-] := IVT dc cfdc le_y.
  exists x => //=.
  by apply: subset_itv xcd; rewrite bnd_simp.
exists c, d; split => //.
rewrite lebesgue_measure_itv.
move: fcfd; rewrite le_eqVlt => /predU1P[<-|fcfd].
  by rewrite subrr ifF.
by rewrite ifT.
Qed.

Lemma lebesgue_measure_gt0 (P : set R) :
  compact P -> is_interval P -> P !=set0 -> ~ is_subset1 P ->
  (0 < mu P)%E.
Proof.
rewrite Rcompact_boundE => /= -[closedP ubndP lbndP].
move/is_intervalP => PE P0 P1.
rewrite PE compact_Rhull//; first by rewrite Rcompact_boundE.
rewrite lebesgue_measure_itv/= lte_fin -EFinD.
rewrite has_bound_not_subset1_inf_sup//.
by rewrite lte_fin subr_gt0 has_bound_not_subset1_inf_sup.
Qed.

End measure_image.

(* https://math.stackexchange.com/questions/520209/removing-isolated-points-to-get-a-perfect-set *)

Section perfect_set_rm.
Context {R : realType}.
Let mu := @lebesgue_measure R.
Local Open Scope ereal_scope.
Local Open Scope classical_set_scope.

Definition oobasis : set (set R) := [set `]ratr x.1, ratr x.2[ | x in setT].

Lemma set0_oobasis : set0 \in oobasis.
Proof.
rewrite inE /oobasis/=.
exists (1, 0)%R => //=.
rewrite -subset0 => x/=; rewrite in_itv/= => /andP[/lt_trans] => /[apply].
by rewrite ltr_rat ltr10.
Qed.

Lemma oobasis_countable : countable oobasis.
Proof.
by rewrite /countable -(card_le_eqr card_rat2); exact: card_image_le.
Qed.

Definition rat_itv (U : set R) := [set pq : (rat * rat)%type |
  (pq.1 < pq.2)%R /\ `]ratr pq.1, ratr pq.2[ `<=` U].

Lemma open_rat_itv (U : set R) : open U ->
  U = \bigcup_(pq in rat_itv U) `]ratr pq.1, ratr pq.2[.
Proof.
move=> openU.
apply/seteqP; split => [x /mem_set Ux|z [i [i12 + iz]]]; last exact.
suff [[p q] Bpq /=xpq] : exists2 pq : (rat * rat)%type,
    pq \in rat_itv U & x \in `]ratr pq.1, ratr pq.2[.
  by exists (p, q) => //=; [exact: set_mem|by rewrite inE in xpq].
have [a [b [r0 [xB BU]]]] := open_subball_rat openU Ux.
exists (a - b, a + b)%R.
  rewrite inE /rat_itv /=; split => //.
    by rewrite ltrBlDr -addrA ltrDl addr_gt0.
  by rewrite raddfB/= raddfD/= -ball_itv.
rewrite inE/= raddfB/= raddfD/=.
by move: xB; rewrite ball_itv inE.
Qed.

Lemma perfect_set_rm (X : set R) :
  compact X -> mu X < +oo ->
  exists B, [/\ B `<=` X, compact B, isolated B = set0 &
    mu B = mu X].
Proof.
move=> compactX boundedX.
pose G : set R := \bigcup_(U in [set U | open U /\ mu (X `&` U) = 0]) U.
have openG : open G by apply: bigcup_open => ? [].
pose K := X `\` G.
have mG : measurable G by exact: open_measurable.
have mX : measurable X by exact: compact_measurable.
have compactK : compact K.
  rewrite /K setDE.
  apply: compact_closedI => //.
  exact: open_closedC.
have G0 : mu (X `&` G) = 0.
  have [F [Fbasis F0] GF] : exists2 F : (set R)^nat,
      (forall i, F i \in oobasis) /\ (forall i, mu (X `&` F i) = 0) &
      G = \bigcup_i F i.
    have GE : G = \bigcup_(U in [set U | oobasis U /\ mu (X `&` U) = 0%R]) U.
      apply/seteqP; split => [r [/= A [oA XA0]]|r].
        rewrite (open_rat_itv oA) => -[pq Apq rpq].
        exists (`]ratr pq.1, ratr pq.2[) => //=.
        split; first by exists pq.
        rewrite /rat_itv /= in Apq.
        apply/eqP; rewrite eq_le measure_ge0 andbT.
        rewrite -XA0 le_measure//= ?inE//=.
          exact: measurableI.
          by apply: measurableI => //; exact: open_measurable.
        by apply: setIS; case: Apq.
      move=> [_/= [[pq _ <-]]] Xpq pqr.
      by exists `]ratr pq.1, ratr pq.2[.
    have /countable_bijP[B] := oobasis_countable.
    (* TODO: write this down in the FAQ *)
    rewrite card_eq_sym => /card_set_bijP[f/=] bijf.
    pose f1 : set R -> nat := pinv B f.
    exists (fun n => if (n \in B) && (mu (X `&` f n) == 0) then f n else set0).
      split.
        move=> n; case: ifPn.
          move=> /andP[/set_mem Bn _].
          apply/mem_set.
          case: bijf => + _ _.
          exact.
        by rewrite set0_oobasis.
      move=> i; case: ifPn=> [|_].
        by move=> /andP[_ /eqP].
      by rewrite setI0 [LHS]measure0.
    rewrite GE bigcup_mkcondr (reindex_bigcup f B)//; [by case: bijf..|].
    rewrite bigcup_mkcond; apply: eq_bigcup => //= i _.
    case: ifPn => //= Bi.
    rewrite /mem/= /in_mem/= /in_set/=.
    by case: asboolP => [->|/eqP/negPf ->//]; rewrite eqxx.
  rewrite GF setI_bigcupr.
  apply/eqP; rewrite eq_le.
  rewrite measure_ge0 andbT.
  apply: (@le_trans _ _ (\sum_(0 <= i <oo) mu (X `&` F i))).
    exact: outer_measure_sigma_subadditive.
  by rewrite eseries0.
have muKX : mu K = mu X.
  rewrite /K [LHS]measureD//= -/mu.
  by rewrite G0 sube0.
have isoK : isolated K = set0.
  rewrite -subset0 => /= x.
  move/isolatedP => [xK /= [U xU UKx]].
  have xG : x \notin G by move: xK; rewrite in_setD => /andP[].
  have mXU0 : mu (X `&` U) > 0.
    rewrite lt_neqAle measure_ge0 andbT eq_sym.
    apply/eqP => XU0.
    have UG : U `<=` G.
      rewrite /G; apply: bigcup_sup => /=; split => //.
      by case: xU.
    move/negP : xG; apply.
    apply/mem_set/UG.
    by case: xU => _; exact: nbhs_singleton.
  have : 0 < mu (K `&` U).
    rewrite /K.
    rewrite setDE setIAC -setDE.
    have mU : measurable U by apply: open_measurable; case: xU.
    rewrite [ltRHS](@measureD _ _ _ mu (X `&` U) G)//.
    - exact: measurableI.
    - rewrite (le_lt_trans _ boundedX)// le_measure// ?inE//.
      exact: measurableI.
    have XUG0 : mu (X `&` U `&` G) = 0.
      apply/eqP.
      rewrite eq_le measure_ge0 andbT.
      rewrite -G0.
      rewrite le_measure// ?inE.
      + by apply: measurableI => //; exact: measurableI.
      + exact: measurableI.
      + by rewrite setIAC; exact: subIsetl.
    by rewrite [X in _ - X]XUG0 sube0.
  by rewrite setIC UKx /mu lebesgue_measure_set1 ltxx.
by exists K; split => //; exact: subDsetl.
Qed.

End perfect_set_rm.

Section lebesgue_regularity_outer_inf.
Local Close Scope ereal_scope.
Context {R : realType}.
Local Notation mu := (@lebesgue_measure R).

(* Theorem 1.17, https://heil.math.gatech.edu/6337/spring11/section1.1.pdf *)
Lemma outer_regularity_outer0 (E : set R) (e : R) : (e > 0)%R ->
  exists U : set R, [/\ open U, E `<=` U & (mu E <= mu U <= mu E + e%:E)%E].
Proof.
move=> e0.
have [U [oU EU mUe]] := @outer_measure_open_le R E e e0.
exists U; split => //; apply/andP; split.
  by rewrite le_outer_measure.
exact: mUe.
Qed.

(* Theorem 1.17 https://heil.math.gatech.edu/6337/spring11/section1.1.pdf *)
(* was outer_regularity_outer *)
Lemma lebesgue_regularity_outer_inf (E : set R) :
  mu E = ereal_inf [set mu U | U in [set U | open U /\ E `<=` U]].
Proof.
apply/eqP; rewrite eq_le; apply/andP; split.
- apply: le_ereal_inf => /= r /= [A [oA EA] <-{r}].
  apply: ereal_inf_le => _ /= [] S_ AS_ <-; exists S_ => //.
  move: AS_ => [mS_ AS_].
  by split; [exact: mS_|exact: (subset_trans EA)].
- apply/lee_addgt0Pr => /= e e0.
  have [U [oU EU /andP[UE UEe]]] := outer_regularity_outer0 E e0.
  apply: ge_ereal_inf => /=.
  exists (mu U) => //.
  by exists U.
Qed.

End lebesgue_regularity_outer_inf.

Lemma cvg_half {R : realType} : (2^-1 ^+ x) @[x --> \oo] --> (0 : R).
Proof.
rewrite (_:(fun n => (2^-1 ^+ n)) = (fun n => geometric 1 2^-1 n)).
   apply: funext => n.
   by rewrite /geometric/= mul1r.
apply: cvg_geometric.
rewrite ger0_norm// invf_lt1//.
exact: ltr1n.
Qed.

Section lebesgue_measure_Gdelta_approx.
Context {R : realType}.

Let mue := (wlength (@idfun R))^*%mu : set R -> \bar R.

Lemma lebesgue_measure_Gdelta_approx (Z : set R) :
  (mue Z < +oo)%E ->
  exists U : (set R)^nat, [/\ (lebesgue_measure (U 0%N) < +oo)%E,
    (forall k, Z `<=` U k), (forall k, open (U k)),
    {homo U : n m / (n <= m)%N >-> (m <= n)%O} &
    mue Z = mue (\bigcap_k U k)].
Proof.
move=> Zoo.
pose delta_ k := 2^-1 ^+ k :> R.
have delta_gt0 k : 0 < delta_ k by rewrite exprn_gt0.
pose Us : set (set R) := [set U | open U /\ Z `<=` U].
have mUfin : ereal_inf [set mue U | U in Us] \is a fin_num.
  by rewrite -lebesgue_regularity_outer_inf ge0_fin_numE.
have := fun k => (@exists2P _ _ _).1
  (@lb_ereal_inf_adherent _ [set mue U | U in Us] _ (delta_gt0 k) mUfin).
move/(@choice _ _ (fun k x => [set mue U | U in Us] x /\
     (x < ereal_inf [set mue U | U in Us] + (delta_ k)%:E)%E)).
move=> [e_] /all_and2[/= + einf].
under [X in X -> _]eq_forall do rewrite exists2E.
move=> /choice[U_].
move=> /all_and2[/all_and2[oU ZU] mUe].
pose V_ := fun n => \bigcap_(i < n.+1) U_ i.
have niV : {homo V_ : n m / (n <= m)%N >-> (m <= n)%O}.
  apply/nonincreasing_seqP => n.
  rewrite /V_ !bigcap_mkord.
  rewrite big_ord_recr/= subsetEset.
  exact: subIsetl.
exists V_; split.
- rewrite /V_ bigcap1.
  rewrite (_: lebesgue_measure = mue)//.
  rewrite mUe.
  apply: (lt_trans (einf 0)).
  apply: lte_add_pinfty; last exact: ltry.
  rewrite -ge0_fin_numE//.
  by apply/ereal_infP => _ [U _ <-]; exact: outer_measure_ge0.
- by move=> n; exact: sub_bigcap.
- by move=> n; exact: bigcap_open.
- exact: niV.
- rewrite [X in _ = _ X](_ : _ = \bigcap_i U_ i).
    rewrite eqEsubset; split.
      move=> x Hx n _.
      by apply: (Hx n.+1) => /=.
    move=> x + n _ k /= kn.
    exact.
  have V0oo : (mue (V_ 0%N) < +oo)%E.
    rewrite /V_ bigcap1 (mUe 0%N) (lt_trans (einf 0%N))//.
    apply: lte_add_pinfty; last by exact: ltry.
    by rewrite -lebesgue_regularity_outer_inf.
  have mV i : measurable (V_ i).
    apply: bigcap_measurable.
      by exists 0%N.
    move=> k /= _.
    exact: open_measurable.
  have mIV : measurable (\bigcap_i V_ i) by exact: bigcap_measurable.
  have pVE n : \bigcap_(i < n) V_ i = \bigcap_(i < n) U_ i.
    case: n.
      by rewrite eqEsubset; split.
    move=> n.
    rewrite eqEsubset; split.
      move=> x Vx k/= kn.
      by apply: (Vx k) => /=.
    move=> x HU k /= kn m /= mk.
    apply: (HU m) => /=.
    exact: leq_trans _ kn.
  have VE : \bigcap_i V_ i = \bigcap_i U_ i.
    rewrite eqEsubset; split.
      move=> x HV n _.
      apply: (HV n) => //.
      by rewrite IIS; right.
    move=> x HU n _ k /= kn.
    exact: (HU k).
  rewrite -VE.
  apply: esym.
  have mueE : (@lebesgue_measure R) = mue by [].
  have /cvg_lim VIV := (@cvg_measure_bigcap _ _ _ lebesgue_measure V_ mV V0oo).
  rewrite -[LHS]VIV//.
  apply: cvg_lim => //.
  rewrite -cvg_shiftS.
  apply: (@squeeze_cvge _ _ _ _ (cst (mue Z)) _ (fun n => mue Z + (delta_ n)%:E)%E).
  - apply: nearW => n/=; apply/andP; split.
      apply: le_outer_measure.
      move=> x Zx k/= _.
      rewrite /V_/= => i _.
      exact: ZU.
    apply: (@le_trans _ _ (mue (U_ n))).
      rewrite le_outer_measure//.
      apply: (@subset_trans _ (V_ n)).
        by apply: bigcap_inf => /=.
      by apply: bigcap_inf => /=.
    by rewrite mUe -[X in X Z]mueE lebesgue_regularity_outer_inf ltW.
  - exact: cvg_cst.
  - rewrite -{2}(adde0 (mue Z)).
    apply: cvgeD.
    + exact: fin_num_adde_defl.
    + exact: cvg_cst.
    + by apply: cvg_EFin; [exact: nearW|exact: cvg_half].
Qed.

End lebesgue_measure_Gdelta_approx.
