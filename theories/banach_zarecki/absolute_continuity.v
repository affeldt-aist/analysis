From HB Require Import structures.
From Stdlib Require Import Bool.
From mathcomp Require Import boot order ssralg ssrnum ssrint interval finmap.
From mathcomp Require Import interval_inference archimedean.
#[warning="-warn-library-file-internal-analysis"]
From mathcomp Require Import unstable.
From mathcomp Require Import boolp contra classical_sets functions.
From mathcomp Require Import cardinality fsbigop interval set_interval.
From mathcomp Require Import reals ereal topology normedtype sequences.
From mathcomp Require Import real_interval esum measure.
From mathcomp Require Import lebesgue_stieltjes_measure lebesgue_measure numfun.
From mathcomp Require Import measurable_realfun.
From mathcomp Require Import realfun exp derive borel_hierarchy bz_mathcomp_extra.

(**md**************************************************************************)
(* # Absolute Continuity                                                      *)
(* ```                                                                        *)
(*        abs_cont a b f == the function f : R -> R is absolutely continuous  *)
(*                          over [a, b]                                       *)
(*   abs_cont_order a bf == equivalent definition of abs_cont where the       *)
(*                          (non-overlapping) intervals forming the           *)
(*                          subdivision or ordered                            *)
(* ```                                                                        *)
(*                                                                            *)
(* `lusinN A f`                                                               *)
(* : the function `f : R -> R` satisfies the Lusin (N) condition over         *)
(* : `A : set R`                                                              *)
(*                                                                            *)
(* ref: An Elementary Proof of the Banach–Zarecki Theorem                     *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section interval_lemmas.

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

End interval_lemmas.

Section variation_lemmas.
Context {R : realType}.
Implicit Types (a b : R) (f : R -> R) (x : R) (s : seq R).

Lemma variation_consE a b f x s :
 variation a b f (x :: s) = `|f x - f a| + variation x b f s.
Proof. by rewrite /variation big_nat_recl. Qed.

Lemma variation_le_total_variation a b s f :
  path <=%R a s -> last a s <= b ->
  ((variation a b f s)%:E <= total_variation a b f)%E.
Proof.
elim: s a.
  move=> a _ ab.
  by rewrite variation_nil; exact: total_variation_ge0.
move=> s0 s1 IH a /= /andP[as0 s0s1] s1b.
have s0b : s0 <= b.
  apply: (le_trans _ s1b).
  move: s0s1.
  case: s1 IH s1b => // s1 s2 _ _.
  move/le_path_min/allP; apply => /=.
  exact: mem_last.
rewrite variation_consE EFinD (total_variationD f as0 s0b).
apply: leeD; first exact: total_variation_ge as0.
exact: IH.
Qed.


Lemma itv_partition_variation_le_total_variation (a b : R) s f :
   itv_partition a b s -> (* maybe path <=%R c s and all (< d) s are necessary *)
   ((variation a b f s)%:E <= total_variation a b f)%E.
Proof.
move=> ps.
apply: le_ereal_sup_tmp.
exists (variation a b f s)%:E => //.
exists (variation a b f s) => //.
by exists s.
Qed.

End variation_lemmas.

Section completed_algebra_lemmas.
Context {d : measure_display} {T : semiRingOfSetsType d} {R : realType}
  (mu : measure T R).
Implicit Types (A B : set T).

Lemma completed_algebra_measurable_eq_measure A B :
  d.-measurable A ->
  mu A = mu B ->
  (completed_algebra_gen mu).-sigma.-measurable B.
Proof.
move=> mA mAB.
rewrite /completed_algebra_gen/=.
rewrite /measurable/=.
rewrite /sigma_algebra/=.
Abort.

End completed_algebra_lemmas.

Section lim_set_lemmas.

(* PR? *)
Lemma ball_is_interval (R : realType) (x e : R) :
  0 < e -> is_interval (ball x e).
Proof. by move=> e0; rewrite ball_itv; exact: interval_is_interval. Abort.

(* TODO: to appear in MCA *)
Lemma bigcap_open (R : topologicalType) (F : (set R) ^nat)  :
  (forall i, open (F i)) ->
  forall i, open (\bigcap_(j < i) F j).
Proof.
move=> HU.
elim.
  rewrite bigcap_mkord.
  rewrite big_ord0.
  exact: openT.
move=> n IH.
rewrite bigcap_mkord big_ord_recr/=.
apply: openI => //.
by rewrite -bigcap_mkord.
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

(* NB: not used *)
Lemma near_at_right_in_itv {R : realFieldType} [a b : R] :
  {in `[a, b[, forall y, \forall x \near y^'+, x \in `]a, b[}.
Proof.
move=> x; rewrite in_itv/= => /andP[ax xb].
near=> y; rewrite in_itv/=; apply/andP; split => //.
by rewrite (le_lt_trans ax).
Unshelve. all: by end_near. Qed.

End lim_set_lemmas.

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
  by move=> x y xab yab; apply: ndf => //; apply: subset_itv_oo_cc.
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

Section not_subset1P.

Lemma not_subset1P {R : realType} (D : set R) (F : {fun D >-> [set: R]}) z :
  ~ is_subset1 (D `&` F @^-1` [set z]) <->
  (exists x y, [/\ x != y, D x, D y, F x = z & F y = z]).
Proof.
split.
  move=> /existsNP[x] /existsNP[y].
  move=> /not_implyP[[/= abx /= FxFr]] /not_implyP[[aby /= FyFr]] /eqP xy.
  by exists x, y.
move=> [x [y [xy xab yab FxFr FyFr]]].
apply/existsNP; exists x; apply/existsNP; exists y.
by apply/not_implyP; split => //; apply/not_implyP; split => //; exact/eqP.
Qed.

End not_subset1P.
(* TODO: PR ここまで *)

Lemma cvg_half {R : realType} : (2^-1 ^+ x) @[x --> \oo] --> (0 : R).
Proof.
rewrite (_:(fun n => (2^-1 ^+ n)) = (fun n => geometric 1 2^-1 n)).
   apply: funext => n.
   by rewrite /geometric/= mul1r.
apply: cvg_geometric.
rewrite ger0_norm// invf_lt1//.
exact: ltr1n.
Qed.

Lemma continuous_increasing_set_bij {R : realType} (f : R -> R) a b (ab : a < b) :
  {within `[a, b], continuous f} ->
  {in `[a, b] &, {homo f : x y / x < y}} ->
  set_bij `[a, b] `[f a, f b] f.
Proof.
move=> cf incf.
split.
- move=> x/=; rewrite 2!in_itv/= => /andP[ax xb]; apply/andP; split.
  + move: ax; rewrite le_eqVlt => /predU1P[-> //|ax].
    apply/ltW/incf; rewrite ?in_itv//=.
    * by rewrite lexx (ltW ab).
    * by rewrite xb andbT ltW.
  + move: xb; rewrite le_eqVlt => /predU1P[-> //|xb].
    apply/ltW/incf; rewrite ?in_itv//=.
    * by rewrite ax/= ltW.
    * by rewrite lexx (ltW ab).
- move=> x y; rewrite 2!inE/= 2!in_itv/= => /andP[ax xb]/andP[ay yb].
  move/eqP; rewrite eq_le => /andP[fxy fyx].
  apply/not_notP => /eqP.
  rewrite neq_lt => /orP[xy|yx].
  + move: fyx => /not_notP; apply.
    apply/negP; rewrite lt_geF//.
    apply: incf; rewrite ?in_itv//=.
    * by rewrite ax xb.
    * by rewrite ay yb.
  + move: fxy => /not_notP; apply.
    apply/negP; rewrite lt_geF//.
    apply: incf; rewrite ?in_itv//=.
    * by rewrite ay yb.
    * by rewrite ax xb.
- apply: segment_continuous_le_surjective => //.
  + exact: ltW.
  + by apply/ltW/incf; rewrite //?boundl_in_itv ?boundr_in_itv bnd_simp/= ltW.
Qed.

Lemma continuous_increasing_image_itv {R : realType} (f : R -> R) a b (ab : a < b) :
  {within `[a, b], continuous f} ->
  {in `[a, b] &, {homo f : x y / x < y}} ->
  f @` `[a, b] = `[f a, f b]%classic.
Proof.
move=> cf incf.
rewrite eqEsubset; split.
  apply: set_bij_sub.
  exact: continuous_increasing_set_bij.
rewrite -surjE.
apply: set_bij_surj.
exact: continuous_increasing_set_bij.
Qed.

Lemma GdeltaIr {T : topologicalType} (U S : set T) : open U ->
  Gdelta S -> Gdelta (U `&` S).
Proof.
move=> oU [V_ oV {S}->]; exists (fun n => if n == 0 then U else V_ n.-1).
- by case.
- by rewrite [RHS](bigcap_splitn 1)/= big_ord1.
Qed.

Lemma GdeltaIl {T : topologicalType} (U S : set T) : open U ->
  Gdelta S -> Gdelta (S `&` U).
Proof. by move=> oU GS; rewrite setIC; exact: GdeltaIr. Qed.

Lemma isolatedP {T : topologicalType} (A : set T) (x : T) :
 isolated A x ->
  x \in A /\ exists2 V, open_nbhs x V & V `&` A = [set x].
Proof.
move=> [zA [V xV VAx]].
split => //.
move: xV; rewrite nbhsE/= => -[B xB BV].
exists B => //.
apply/seteqP; split => [z [Bz Az]|].
  by rewrite -VAx; split => //; exact: BV.
move=> z/= ?; subst z.
move/seteqP : VAx => [_ /(_ x erefl)[Vx Ax]].
split => //.
by case: xB.
Qed.

(* unused *)
Section locally_finite.
Context {T : topologicalType}.

(* https://proofwiki.org/wiki/Definition:Locally_Finite_Set_of_Subsets *)
Definition restr_sets (F : set (set T)) (U : set T) :=
     [set A | F A /\ A `&` U !=set0].

Definition locally_finite :=
  [set F : (set (set T)) | forall x : T, exists U : set T, nbhs x U /\
     finite_set (restr_sets F U)].

Let open_disj_set (F : set (set T)) :=
   [set U | open U /\ finite_set (restr_sets F U)].

(* https://proofwiki.org/wiki/
     Open_Set_Disjoint_from_Set_is_Disjoint_from_Closure *)
(* for closures_locally_finite *)
Lemma disj_set_closure (A B : set T) :
  open B -> [disjoint A & B] -> [disjoint (closure A) & B].
Proof.
move=> oB disjAB.
apply/disj_setPLR.
rewrite (closure_id (~` B)).1.
  by rewrite closedC.
by apply: closureS; exact/disj_setPLR.
Qed.

Lemma closure_image_restr_setsE (F : set (set T)) (U : set T) :
  open U ->
  restr_sets (closure @` F) U = closure @` (restr_sets F U).
Proof.
move=> oU.
rewrite eqEsubset; split.
- move=> Y [[X FX cXY] /set0P/negP YU0].
  exists X => //.
  split => //.
  apply/set0P/negP.
  move/eqP/disj_set2P/(disj_set_closure oU)/disj_set2P/eqP.
  by rewrite cXY.
- move=> Y [X [Fx [x [Xx Ux]] cXY]].
  split.
  by rewrite -cXY; exists X.
  exists x; split => //.
  rewrite -cXY.
  exact: subset_closure.
Qed.

Lemma restr_sets_subset (F : set (set T)) (A B : set T) :
  A `<=` B -> restr_sets F A `<=` restr_sets F B.
Proof.
move=> AB X [FX XA0].
split => //.
apply: (@subset_nonempty _ (X `&` A)) => //.
exact: setIS.
Qed.

Lemma restr_sets_subset_finite_set (F : set (set T)) (A B : set T) :
  A `<=` B -> finite_set (restr_sets F B) -> finite_set (restr_sets F A).
Proof.
move=> AB.
apply: sub_finite_set.
exact: restr_sets_subset.
Qed.

(* https://proofwiki.org/wiki/
     Closures_of_Elements_of_Locally_Finite_Set_is_Locally_Finite *)
(* for closed_locally_finite_bigcup_closed *)
Lemma closures_locally_finite (F : set (set T)) :
  locally_finite F ->
    locally_finite (closure @` F).
Proof.
move=> lF.
set BB := [set B | exists A, A \in F /\ B = closure A].
move=> x.
have [U [Ux finFU]]:= lF x.
exists (interior U); split=> //.
  exact: nbhs_interior.
rewrite closure_image_restr_setsE//; first exact: open_interior.
apply: finite_image.
apply: restr_sets_subset_finite_set finFU.
exact: interior_subset.
Qed.

Definition open_coverT :=
  [set F : set (set T) |
      (forall A, F A -> open A) /\ (\bigcup_(A in F) A = [set: T])].

Lemma open_coverTP (F : set (set T)) : open_coverT F <->
  ((forall A, F A -> open A) /\ (forall x : T, exists A, F A /\ A x)).
Proof.
split => -[H1 H2].
- split => //.
  move=> x.
  have : [set: T] x by [].
  rewrite -H2 => -[A FA Ax].
  by exists A; split.
- split => //.
  rewrite eqEsubset; split => x//= _.
  have [A [FA Ax]] := H2 x.
  by exists A.
Qed.

Lemma open_coverT_open (F : set (set T)) A : open_coverT F ->
  F A -> open A.
Proof. move=> [+ _]; exact. Qed.

Lemma open_coverT_coverT (F : set (set T)) : open_coverT F ->
  \bigcup_(A in F) A = [set: T].
Proof. by move=> [_ +]. Qed.

Lemma open_coverT_point (F : set (set T)) : open_coverT F ->
(forall x : T, exists A, F A /\ A x).
Proof. by move/open_coverTP=> [_ +]. Qed.

(* https://proofwiki.org/wiki/Characterization_of_Open_Set_by_Open_Cover *)
Lemma open_open_coverT_subspace (F : set (set T)) E :
  open_coverT F ->
  open E <-> (forall U, F U -> (@open (subspace U) E)).
Proof.
move=> ocF.
split.
- move=> oE U FU.
  have oU : open U by exact: (@open_coverT_open F).
  rewrite -open_setIS//.
  exact: openI => //.
- move=> oF.
  have {}oF : forall U : set T, F U -> (@open T (E `&` U)).
    move=> U FU.
    rewrite open_setIS//; first last.
      exact: oF.
    exact: (@open_coverT_open F).
  rewrite -(setIT E).
  rewrite -(open_coverT_coverT ocF).
  rewrite setI_bigcupr.
  apply: bigcup_open => U FU.
  exact: oF.
Qed.

(* https://proofwiki.org/wiki/Characterization_of_Closed_Set_by_Open_Cover *)
Lemma closed_open_coverT_subspace (F : set (set T)) E :
  open_coverT F ->
  closed E <-> (forall U, F U -> (@closed (subspace U) E)).
Proof.
move=> ocF; split=> [cE|cEU].
- move=> U FU.
  have oU : open U.
    move: ocF.
      rewrite /open_coverT/= => -[].
      by move/(_ U FU).
  rewrite -openC.
  rewrite -open_setIS => //.
  apply: openI => //.
  by rewrite openC.
- rewrite -openC.
  apply/(open_open_coverT_subspace _ ocF).
  move=> U FU.
  rewrite openC.
  exact: cEU.
Qed.

Lemma restr_sets_bigcupIl (F : set (set T)) (U : set T) :
 \bigcup_(A in F) (U `&` A) = \bigcup_(A in (restr_sets F U)) (U `&` A).
Proof.
rewrite (bigcupID (restr_sets F U) _ F) -[RHS]setU0; congr setU => //.
  by rewrite (setIidr _)//; move=> ?[].
apply: bigcup0 => A.
rewrite /restr_sets/= => -[FA ].
rewrite -implypN => /(_ FA).
move/set0P/negP/negbNE/eqP.
by rewrite setIC.
Qed.

Section closed_locally_finite_bigcup_closed.

Arguments open : clear implicits.
Arguments closed : clear implicits.

Lemma closed_subspaceTI (A U: set T) :
closed (subspace A) U = closed (subspace A) (A `&` U).
Proof.
apply: propext.
split=> cAU.
- apply: closedI => //.
  exact: closed_subspaceT.
- rewrite -{1}(setTI U).
  rewrite -(setUv A).
  rewrite setIUl.
  apply: closedU => //.
  rewrite -openC.
  rewrite setCI setCK.
  rewrite -(setUIDK (A `|` ~` U) A).
  apply: openU.
  + rewrite setUK.
    exact: open_subspaceT.
  + rewrite setDUD setDv set0U.
    apply: open_subspace_out.
    exact: subDsetr.
Qed.

(* https://proofwiki.org/wiki/
     Union_of_Closed_Locally_Finite_Set_of_Subsets_is_Closed *)
Lemma closed_locally_finite_bigcup_closed (F : set (set T)) :
  locally_finite F ->
  (forall A : set T, F A -> closed T A) ->
  closed T (\bigcup_(A in F) A).
Proof.
move=> lF clF.
set UU := open_disj_set F.
have cover_UU : open_coverT UU.
  apply/open_coverTP.
  split; first by move=> + [].
  move=> x.
  have [A [+ finFA]] := lF x.
  rewrite nbhsE/= => -[U].
  rewrite open_nbhsE => -[oU Ux] UA.
  exists U; split => //; last by move/nbhs_singleton : Ux.
  split => //.
  apply: sub_finite_set finFA.
  move=> X; rewrite /restr_sets/= => -[FX XU0]; split=> //.
  apply: subset_nonempty XU0.
  exact: setIS.
apply/(closed_open_coverT_subspace _ cover_UU).
move=> U [oU finFU].
rewrite closed_subspaceTI.
rewrite setI_bigcupr.
rewrite restr_sets_bigcupIl.
apply: bigcup_closed.
  exact: finFU.
move=> /= A FUA.
apply: closedI.
  exact: closed_subspaceT.
apply: closed_subspaceW.
apply: clF.
by case: FUA.
Qed.

End closed_locally_finite_bigcup_closed.

(* https://proofwiki.org/wiki/Closure_of_Union_contains_Union_of_Closures *)
Lemma subset_closure_bigcup (A : set (set T)) :
  \bigcup_(X in A) closure X `<=` closure (\bigcup_(X in A) X).
Proof.
apply: bigcup_sub => X AX.
by apply: closureS => ?; exists X.
Qed.

Lemma locally_finite_closure_bigcupE (A : set (set T)) :
locally_finite A ->
  closure (\bigcup_(X in A) X) = \bigcup_(X in A) (closure X).
Proof.
move=> lA.
have lcA : locally_finite (closure @` A).
  exact: closures_locally_finite.
have cUcA : closed (\bigcup_(B in A) (closure B)).
  rewrite -(bigcup_image _ closure)/=.
  apply: closed_locally_finite_bigcup_closed.
  - exact: closures_locally_finite.
  - move=> _ [? _ <-]; exact: closed_closure.
rewrite eqEsubset; split.
- rewrite ((closure_id _).1 cUcA); apply: closureS.
  by apply: subset_bigcup => ? _; exact: subset_closure.
- exact: subset_closure_bigcup.
Qed.

End locally_finite.

Definition is_subset2 {T : eqType} (A : set T) :=
  exists r s : T, r != s /\ A = [set r; s].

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

(* NB: work starts here *)

Lemma measure_is_completeP {d} {T : measurableType d} {R : realType}
  (mu : {measure set T -> \bar R}) :
  measure_is_complete mu <->
  (forall B, measurable B -> mu B = 0 -> forall A, A `<=` B -> measurable A).
Proof.
split.
- by move=> cmu B mB B0 A AB; apply: cmu; exists B.
- by move=> Hmu A [B [mB B0 AB]]; exact: Hmu AB.
Qed.

(*mu^*(A)=0 -> A satisfies caratheodory criterion

https://math.stackexchange.com/questions/2913728/complete-measures-and-complete-sigma-algebras*)

(*
Lemma Gdelta_restriction_open (R : topologicalType) (S U : set R) :
Gdelta S -> open U -> S `<=` U -> exists (s_ : (set R)^nat),
  [/\ (forall n, s_ n `<=` U), (forall n, open (s_ n)) & S = \bigcap_i s_ i].
Proof.
move=> [s'_ os'_ US] oU SU.
exists (fun n => (s'_ n) `&` U); split.
    by move=> ?; apply: subIsetr.
  by move=> ?; apply: openI.
by rewrite bigcapIl// setIidl// -US.
Qed.

Definition Gdelta_restr (R :topologicalType) (S U : set R)
(GdeltaS : Gdelta S) (openU : open U) (SU : S `<=` U) :=
sval (cid (Gdelta_restriction_open GdeltaS openU SU)).

Arguments Gdelta_restr {R} S U.

Lemma Gdelta_restrE (R : topologicalType) (S U : set R)
(GdeltaS : Gdelta S) (openU : open U) (SU : S `<=` U) (n : nat) :
  let S_ := sval (cid2 GdeltaS) in
  Gdelta_restr S U GdeltaS openU SU n = U `&` (S_ n) .
Proof.
move=> S_.
rewrite /S_.
have := Gdelta_restriction_open GdeltaS openU SU.
rewrite /Gdelta_restr.
case: cid.
Abort.

Lemma Gdelta_restriction_Gdelta (R : topologicalType) (S U : set R) :
Gdelta S -> Gdelta U -> S `<=` U -> exists (s_ : (set R)^nat),
  [/\ (forall n, s_ n `<=` U), (forall n, open (s_ n)) & S = \bigcap_i s_ i].
Proof.
move=> GdS [u'_ ou'_ UU] SU.
have Su'_ n : S `<=` u'_ n.
  admit.
have Gdr n := Gdelta_restr S (u'_ n) GdS (ou'_ n) (Su'_ n).
exists (fun n => Gdr n n).
split.
- move=> n.
  move=> x.
Abort.

(*Lemma Gdelta_restrS (R : topologicalType) (U S : set R)
(GdS : Gdelta S) (oU : open U) (SU : S `<=` U) :
  forall n, Gdelta_restr GdS oU SU n `<=` U.
Proof.
move=> n.
rewrite /Gdelta_restr.
have := Gdelta_restriction_open GdS oU SU.
case: cid.
rewrite /=.
move=> x.
by move=> [].
*)
 *)

(* TODO: this is more related to ordering of lists of bounds rather than abs cont, mv elsewhere?*)
Section for_abs_cont.
Context {R : realType}.

Let incl_itv_lb a (b : itv_bound R) (B : nat -> R * R) :
  (forall i, (B i).1 < (B i).2) ->
  (forall i, `](B i).1, (B i).2[ `<=`
             [set` Interval (BLeft a) b] (*NB: closed on the left*)) ->
  forall i, a <= (B i).1.
Proof.
move=> B12 Bab i; rewrite leNgt; apply/negP => Bi1a.
have := Bab i.
move=> /(_ (((B i).1 + minr a (B i).2)/2)).
rewrite /= !in_itv/= midf_lt//=; first by rewrite lt_min Bi1a B12.
have : ((B i).1 + minr a (B i).2) / 2 < (B i).2.
  by rewrite ltr_pdivrMr// mulr_natr mulr2n ltr_leD// ge_min lexx orbT.
move=> /[swap] /[apply] /andP[+ _].
rewrite ler_pdivlMr// mulr_natr mulr2n leNgt => /negP; apply.
by rewrite ltr_leD// ge_min lexx.
Qed.

Lemma incl_itv_lb_nat a (b : itv_bound R) n (B : nat -> R * R) :
  (forall i, (i < n)%N -> (B i).1 < (B i).2) ->
  (forall i, (i < n)%N -> `](B i).1, (B i).2[ `<=`
             [set` Interval (BLeft a) b] (*NB: closed on the left*)) ->
  forall i, (i < n)%N -> a <= (B i).1.
Proof.
move: n => [_ _ []//|n] H1 H2 i ni.
have /= := (@incl_itv_lb a b (B \o @inord n) _ _ (Ordinal ni)).
rewrite inordK//; apply => j.
- exact: H1.
- exact: H2.
Qed.

Let incl_itv_ub (a : itv_bound R) b (B : nat -> R * R) :
  (forall i, (B i).1 < (B i).2) ->
  (forall i, `](B i).1, (B i).2[ `<=`
              [set` Interval a (BRight b)] (*NB: closed on the right*)) ->
  forall i, (B i).2 <= b.
Proof.
move=> B12 Bab i; rewrite leNgt; apply/negP => Bi2b.
have := Bab i.
move=> /(_ ((maxr (B i).1 b + (B i).2)/2)).
rewrite /= !in_itv/= midf_lt//=; first by rewrite gt_max Bi2b B12.
rewrite andbT.
have : (B i).1 < (maxr (B i).1 b + (B i).2) / 2.
  by rewrite ltr_pdivlMr// mulr_natr mulr2n ler_ltD// le_max lexx.
move=> /[swap] /[apply] /andP[_].
rewrite ler_pdivrMr// mulr_natr mulr2n leNgt => /negP; apply.
by rewrite ler_ltD// le_max lexx orbT.
Qed.

Lemma incl_itv_ub_nat (a : itv_bound R) b n (B : nat -> R * R) :
  (forall i, (i < n)%N -> (B i).1 < (B i).2) ->
  (forall i, (i < n)%N -> `](B i).1, (B i).2[ `<=`
              [set` Interval a (BRight b)] (*NB: closed on the right*)) ->
  forall i, (i < n)%N -> (B i).2 <= b.
Proof.
move: n => [_ _ []//|n] H1 H2 i ni.
have /= := (@incl_itv_ub a b (B \o @inord n) _ _ (Ordinal ni)).
rewrite inordK//; apply => j.
- exact: H1.
- exact: H2.
Qed.

End for_abs_cont.

Lemma disjoint_itv_le {R : realType } (a b c d : R) : (a < b)%R -> (c < d)%R ->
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

Section absolute_continuity_def.
Context {R : realType}.

Definition abs_cont (a b : R) (f : R -> R) := forall e : {posnum R},
  exists d : {posnum R}, forall n (B : nat -> R * R),
    [/\ (forall i, (i < n)%N ->
          (B i).1 < (B i).2 /\ `](B i).1, (B i).2[ `<=` `[a, b]),
        trivIset `I_n (fun i => `](B i).1, (B i).2[%classic) &
        \sum_(k < n) ((B k).2 - (B k).1) < d%:num] ->
        \sum_(k < n) `|f (B k).2 - f ((B k).1)| < e%:num.

Definition abs_cont_order (a b : R) (f : R -> R) := forall e : {posnum R},
  exists d : {posnum R}, forall n (B : nat -> R * R),
    [/\ (forall i, (i < n)%N ->
          ((B i).1 < (B i).2 /\ `](B i).1, (B i).2[ `<=` `[a, b])),
        (forall i j : 'I_n, (i < j)%N -> (B i).2 <= (B j).1),
        trivIset `I_n (fun i => `](B i).1, (B i).2[%classic) &
        \sum_(k < n) ((B k).2 - (B k).1) < d%:num] ->
        \sum_(k < n) `|f (B k).2 - f ((B k).1)| < e%:num.

End absolute_continuity_def.

Section abs_contP.
Context {R : realType}.

From mathcomp Require Import perm fingroup.

Let lt_itv (B : (R * R)^nat) i j := (i == j) || ((B i).2 <= (B j).1).

Lemma abs_contP (a b : R) (f : R -> R) : abs_cont a b f <-> abs_cont_order a b f.
Proof.
split=> [h e|h e].
  have {h}[d h] := h e.
  by exists d => n B [BS B21 tB] Bd; exact: (h n B).
have {h}[d h] := h e; exists d => n B [BS tB Bd].
pose ordered_indices : seq nat := sort (lt_itv B) (iota 0 n).
pose g_nat : nat -> nat := nth 0 ordered_indices.
have g_nat_ub (i : 'I_n) : (g_nat i < n)%N.
  apply/(@all_nthP _ [pred x | x < n]%N).
    by apply/allP => x /=; rewrite mem_sort mem_iota add0n leq0n.
  by rewrite size_sort size_iota.
pose g : {ffun 'I_n -> 'I_n} := [ffun i => Ordinal (g_nat_ub i)].
have g_nat_inj : {in gtn n &, injective g_nat}.
  move=> /= i j /[!inE] ni nj.
  rewrite /g_nat /= /ordered_indices.
  have : uniq ordered_indices by rewrite sort_uniq// iota_uniq.
  move/uniqP => /(_ 0) /[apply].
  rewrite !inE !size_sort !size_iota.
  exact.
have g_inj : injectiveb g.
  apply/injectiveP => /= i j.
  rewrite /g /= !ffunE.
  move/(congr1 val)/g_nat_inj.
  rewrite !inE => /(_ (ltn_ord i) (ltn_ord j)) ij.
  exact/val_inj.
pose Bg : 'I_ n -> R * R := B \o (fun x => g x).
pose Bg_nat (i : nat) : R * R := match Bool.bool_dec (i < n)%N true with
  | left H => Bg (@Ordinal n _ H)
  | _ => B 0
  end.
have nbBg_nat (i j : 'I_n ) : (i < j)%N -> (Bg_nat i).2 <= (Bg_nat j).1.
  move=> ij.
  rewrite /Bg_nat; case: Bool.bool_dec => [ni|]; last by rewrite ltn_ord.
  case: Bool.bool_dec => [nj|]; last by rewrite ltn_ord.
  rewrite /Bg /=.
  suff: lt_itv B (g_nat i) (g_nat j).
    rewrite /lt_itv => /predU1P[|].
      move/injectiveP in g_inj.
      move/g_nat_inj.
      rewrite !inE ni nj => /(_ erefl erefl) ji.
      by rewrite ji ltnn in ij.
    by rewrite /g/= !ffunE/=; exact.
  have := @sorted_ltn_nth_in _ _ (lt_itv B).
  apply => //.
  - move=> x y z.
    rewrite !mem_sort !mem_iota !add0n !leq0n/= => xn yn zn.
    rewrite /lt_itv => /predU1P[->|yx].
      move=> /predU1P[->|->].
        by rewrite eqxx.
      by rewrite orbT.
    move=> /predU1P[<-|xz].
      by rewrite yx orbT.
    have [->//|yz/=] := eqVneq y z.
    rewrite (le_trans yx)// (le_trans _ xz)// ltW//.
    exact: (BS _ xn).1.
  - apply: (@sort_sorted_in _ [pred x | x < n]%N).
      move=> x y; rewrite !inE => xn yn.
      rewrite /lt_itv; have [//|/= xy] := eqVneq x y.
      apply/orP/disjoint_itv_le.
      - exact: (BS _ xn).1.
      - exact: (BS _ yn).1.
      - by move/trivIsetP : tB => /(_ (Ordinal xn) (Ordinal yn)); exact.
    by apply/allP => /= y; rewrite mem_iota leq0n.
  - by rewrite inE size_sort size_iota.
  - by rewrite inE size_sort size_iota.
pose permg : {perm 'I_n} := Perm g_inj.
have K : \sum_(k < n) `|f (B k).2 - f (B k).1| =
     \sum_(k < n) `|f (Bg_nat k).2 - f (Bg_nat k).1|.
  rewrite (reindex_onto permg permg^-1%g)//=; first by move=> i _; rewrite permKV.
  apply/eq_big.
    by move=> i; rewrite /= permK eqxx.
  move=> i _.
  rewrite /Bg_nat; case: Bool.bool_dec => /=; last by rewrite (ltn_ord i).
  move=> ni.
  rewrite /Bg/= /permg/=.
  suff : Perm g_inj i = g (Ordinal ni) by move=> <-.
  rewrite unlock/=.
  rewrite (_ : Ordinal ni = i)//.
  exact/val_inj.
rewrite K; apply: h; split => //.
- move=> i ni; split.
    rewrite /Bg_nat; case: Bool.bool_dec => //= ni'.
    rewrite /Bg/=.
    exact: (BS _ _).1.
  rewrite /Bg_nat; case: Bool.bool_dec => //= ni'.
  rewrite /Bg/=.
  exact: (BS _ _).2.
- apply/trivIsetP => /= i j ni nj ij.
  rewrite /Bg_nat; case: Bool.bool_dec => //= ni'.
  rewrite /Bg/=; case: Bool.bool_dec => //= nj'.
  move/trivIsetP : tB; apply => //=.
  apply: contra ij => /eqP.
  rewrite {permg}.
  move: g_inj => /injectiveP g_inj H.
  have /(_ _)/(congr1 val)/eqP := g_inj (Ordinal ni') (Ordinal nj').
  apply.
  exact/val_inj.
- rewrite [ltLHS](_ : _ = \sum_(k < n) ((B k).2 - (B k).1))//.
  rewrite [RHS](reindex_onto permg permg^-1%g)//=; first by move=> i _; rewrite permKV.
  apply/eq_big.
    by move=> i; rewrite /= permK eqxx.
  move=> i _.
  rewrite /Bg_nat; case: Bool.bool_dec => [ni|]; last by rewrite (ltn_ord _).
  rewrite /Bg/= /permg/=.
  suff : Perm g_inj i = g (Ordinal ni) by move=> <-.
  rewrite unlock/=.
  rewrite (_ : Ordinal ni = i)//.
  exact/val_inj.
Qed.

End abs_contP.

Section tmp.
Context {R : realType}.

Lemma nonincreasing_at_right_cvgr2 (f : R -> R) a (b : itv_bound R) :
 (BRight a < b)%O ->
    {in Interval (BLeft a) b &, nonincreasing_fun f} ->
    has_ubound (f @` [set` Interval (BLeft a) b]) ->
  f x @[x --> a ^'+] --> sup (f @` [set` Interval (BLeft a) b]).
Proof.
move=> ab lef ubf; set M := sup _.
have supf : has_sup [set f x | x in [set` Interval (BLeft a) b]].
  split => //; case: b ab {lef ubf M} => [[|] t ta|[]] //=.
  - exists (f ((a + t) / 2)), ((a + t) / 2) => //=.
    rewrite in_itv/= midf_le/=; first by rewrite ltW.
    by rewrite midf_lt//.
  - exists (f ((a + t) / 2)), ((a + t) / 2) => //=.
    rewrite in_itv/=.
    rewrite midf_le//=; first exact: ltW.
    by rewrite midf_le// ltW.
  - exists (f (a + 1)), (a + 1) => //=.
    by rewrite in_itv/= andbT lerDl.
apply/(@cvgrPdist_le _ R^o) => _/posnumP[e].
have {supf} [p [ap pb]] :
    exists p, [/\ a <= p, (BLeft p < b)%O & M - e%:num <= f p].
  have [_ -[p apb] <- /ltW efp] := sup_adherent (gt0 e) supf.
  move: apb; rewrite /= in_itv/= -[X in _ && X]/(BLeft p < b)%O => /andP[ap pb].
  by exists p; split => //.
move: ap; rewrite le_eqVlt => /predU1P[?|ap].
  subst p.
  admit.
rewrite lerBlDr {}/M.
move: b ab pb lef ubf => [[|] b|[//|]] ab pb lef ubf; set M := sup _ => Mefp.
- near=> r; rewrite ler_distl; apply/andP; split.
  + suff: f r <= M by apply: le_trans; rewrite lerBlDr lerDl.
    apply: ub_le_sup => //=; exists r => //; rewrite in_itv/=.
    apply/andP; split; near: r; [|exact: nbhs_right_lt].
    exact: nbhs_right_ge.
  + rewrite (le_trans Mefp)// lerD2r lef//=; last 2 first.
      by rewrite in_itv/= ltW//.
      near: r.
      by apply: nbhs_right_le.
    by apply/andP; split; near: r; [exact: nbhs_right_ge|exact: nbhs_right_lt].
- near=> r; rewrite ler_distl; apply/andP; split.
  + suff: f r <= M by apply: le_trans; rewrite lerBlDr lerDl.
    apply: ub_le_sup => //=; exists r => //; rewrite in_itv/=.
    apply/andP; split; near: r; [exact: nbhs_right_ge|].
    by apply: nbhs_right_le.
  + rewrite (le_trans Mefp)// lerD2r lef//=; last 2 first.
      by rewrite in_itv/= ltW.
      near: r.
      by apply: nbhs_right_le.
    by apply/andP; split; near: r; [exact: nbhs_right_ge|exact: nbhs_right_le].
- near=> r; rewrite ler_distl; apply/andP; split.
  suff: f r <= M by apply: le_trans; rewrite lerBlDr lerDl.
  apply: ub_le_sup => //=; exists r => //; rewrite in_itv/= andbT.
    by near: r; apply: nbhs_right_ge.
  rewrite (le_trans Mefp)// lerD2r lef//.
  - by rewrite in_itv/= andbT; near: r; exact: nbhs_right_ge.
  - by rewrite in_itv/= ltW.
  - near: r.
    by apply: nbhs_right_le.
Unshelve. all: by end_near. Abort.

Lemma nondecreasing_at_right_cvgr2 (f : R -> R) a (b : itv_bound R) : (BLeft a < b)%O ->
    {in Interval (BLeft a) b &, nondecreasing_fun f} ->
    has_lbound (f @` [set` Interval (BLeft a) b]) ->
  f x @[x --> a ^'+] --> inf (f @` [set` Interval (BLeft a) b]).
Proof.
move=> ab nif hlb; set M := inf _.
have ndNf : {in Interval (BLeft a) b &, nonincreasing_fun (\- f)}.
  by move=> r s rab sab /nif; rewrite lerN2; exact.
have hub : has_ubound [set (\- f) x | x in [set` Interval (BLeft a) b]].
  apply/has_ub_lbN; rewrite image_comp/=.
  rewrite [X in has_lbound X](_ : _ = f @` [set` Interval (BLeft a) b])//.
  by apply: eq_imagel => y _ /=; rewrite opprK.
(*have /cvgN := nonincreasing_at_right_cvgr ab ndNf hub.
rewrite opprK [X in _ --> X -> _](_ : _ =
    inf (f @` [set` Interval (BRight a) b]))//.
by rewrite /inf; congr (- sup _); rewrite image_comp/=; exact: eq_imagel.
Qed.*) Abort.

Local Open Scope ereal_scope.

Lemma nondecreasing_at_right_cvge2 (f : R -> \bar R) a (b : itv_bound R) :
    (BLeft a < b)%O ->
    {in Interval (BLeft a) b &, nondecreasing_fun f} ->
  f x @[x --> a ^'+] --> ereal_inf (f @` [set` Interval (BLeft a) b]).
Proof.
move=> ab ndf; set S := (X in ereal_inf X); set l := ereal_inf S.
have [Snoo|Snoo] := pselect (S -oo).
(*  case: (Snoo) => N/=.
  rewrite in_itv/= -[X in _ && X]/(BLeft N < b)%O => /andP[aN Nb] fNpoo.
  have Nf n : (a < n <= N)%R -> f n = -oo.
    move=> /andP[an nN]; apply/eqP.
    rewrite eq_le leNye andbT -fNpoo ndf//.
      by rewrite in_itv/= -[X in _ && X]/(BLeft n < b)%O an (le_lt_trans _ Nb).
    by rewrite in_itv/= -[X in _ && X]/(BLeft N < b)%O (lt_le_trans an nN).
  have -> : l = -oo.
    by rewrite /l /ereal_inf /ereal_sup supremum_pinfty//=; exists -oo.
  apply: cvg_near_cst; exists (N - a)%R => /=; first by rewrite subr_gt0.
  move=> y /= + ay; rewrite ltr0_norm ?subr_lt0// opprB => ayNa.
  by rewrite Nf// ay/= -(subrK a y) -lerBrDr ltW.*) admit.
have [lnoo|lnoo] := eqVneq l -oo.
(*
  rewrite lnoo; apply/cvgeNyPle => M.
  have /ereal_inf_lt[x [y]]/= : M%:E > l by rewrite lnoo ltNyr.
  rewrite in_itv/= -[X in _ && X]/(BLeft y < b)%O/= => /andP[ay yb] <- fyM.
  exists (y - a)%R => /=; first by rewrite subr_gt0.
  move=> z /= + az.
  rewrite ltr0_norm ?subr_lt0// opprB ltrBlDr subrK => zy.
  rewrite (le_trans _ (ltW fyM))// ndf ?ltW//.
    by rewrite in_itv/= -[X in _ && X]/(BLeft z < b)%O/= az/= (lt_trans _ yb).
  by rewrite in_itv/= -[X in _ && X]/(BLeft y < b)%O/= (lt_trans az zy). *)admit.
have [fpoo|fpoo] := pselect {in Interval (BRight a) b, forall x, f x = +oo}.
(*
  rewrite {}/l in lnoo *; rewrite {}/S in Snoo lnoo *.
  rewrite [X in ereal_inf X](_ : _ = [set +oo]).
    rewrite ereal_inf1; apply/cvgeyPgey; near=> M.
    move: b ab {ndf lnoo Snoo} fpoo => [[|] b|[//|]] ab fpoo.
    - near=> x; rewrite fpoo ?leey// in_itv/=.
      by apply/andP; split; near: x; [exact: nbhs_right_gt|exact: nbhs_right_lt].
    - near=> x; rewrite fpoo ?leey// in_itv/=.
      by apply/andP; split; near: x; [exact: nbhs_right_gt|exact: nbhs_right_le].
    - near=> x; rewrite fpoo ?leey// in_itv/= andbT.
      by near: x; exact: nbhs_right_gt.
  apply/seteqP; split => [_ [n _] <- /[!fpoo]//|_ ->].
  move: b ab ndf lnoo Snoo fpoo => [[|] s|[//|]] ab ndf lnoo Snoo fpoo /=.
  - by exists ((a + s) / 2)%R; rewrite ?fpoo// in_itv/= !midf_lt.
  - by exists ((a + s) / 2)%R; rewrite ?fpoo// in_itv/= !(midf_lt, midf_le)// ltW.
  - by exists (a + 1)%R; rewrite ?fpoo// in_itv/= andbT ltrDl.*) admit.
have [/ereal_inf_pinfty lpoo|lpoo] := eqVneq l +oo.
  (*by exfalso; apply/fpoo => r rab; rewrite (lpoo (f r))//; exists r.*) admit.
have l_fin_num : l \is a fin_num by admit (*rewrite fin_numE lpoo lnoo*).
set A := [set r | [/\ (a < r)%R, (BLeft r < b)%O & f r != +oo]].
have f_fin_num r : r \in A -> f r \is a fin_num.
  rewrite inE /A/= => -[ar rb] frnoo; rewrite fin_numE frnoo andbT.
  apply: contra_notN Snoo => /eqP frpoo.
  (*by exists r => //=; rewrite in_itv/= -[X in _ && X]/(BLeft r < b)%O ar rb.*) admit.
have [x [ax xb fxpoo]] : A !=set0.
  apply/set0P/negP => /eqP A0; apply/fpoo => x.
  rewrite in_itv/= -[X in _ && X]/(BLeft x < b)%O => /andP[ax xb].
  apply/eqP/negPn/negP => unnoo.
  by move/seteqP : A0 => [+ _] => /(_ x); apply; rewrite /A/= ax.
have axA r : (a < r <= x)%R -> r \in A.
  move=> /andP[ar rx]; move: (rx) => /ndf rafx; rewrite /A /= inE; split => //.
    by rewrite (le_lt_trans _ xb).
  apply/negP => /eqP urnoo.
  move: rafx; rewrite urnoo.
  (*rewrite in_itv/= -[X in _ && X]/(BLeft r < b)%O ar/=.
  rewrite in_itv/= -[X in _ && X]/(BLeft x < b)%O ax/=.
  by rewrite leye_eq (negbTE fxpoo) -falseE; apply; rewrite (le_lt_trans _ xb).*) admit.
rewrite -(@fineK _ l)//; apply/fine_cvgP; split.
  exists (x - a)%R => /=; first by rewrite subr_gt0.
  move=> z /= + az.
  rewrite ltr0_norm ?subr_lt0// opprB ltrBlDr subrK// => zx.
  by rewrite f_fin_num// axA// az/= ltW.
set g := fun n => if (a < n < x)%R then fine (f n) else fine (f x).
have <- : inf [set g x | x in [set` Interval (BLeft a) b]] = fine l.
  apply: EFin_inj; rewrite -ereal_inf_EFin//.
    - exists (fine l) => /= _ [m _ <-]; rewrite /g /=.
      case: ifPn => [/andP[am mx]|].
        rewrite fine_le// ?f_fin_num//; first by rewrite axA// am (ltW mx).
        apply: ereal_inf_lbound; exists m => //=.
        (*rewrite in_itv/= -[X in _ && X]/(BLeft m < b)%O am/=.
        by rewrite (le_lt_trans _ xb) ?ltW.*) admit.
      rewrite negb_and -!leNgt => /orP[ma|xm].
        rewrite fine_le// ?f_fin_num ?inE//.
        apply: ereal_inf_lbound; exists x => //=.
(*        by rewrite in_itv/= -[X in _ && X]/(BLeft x < b)%O ax xb.*) admit.
      rewrite fine_le// ?f_fin_num ?inE//.
      apply: ereal_inf_lbound; exists x => //=.
(*      by rewrite in_itv/= -[X in _ && X]/(BLeft x < b)%O ax xb.*) admit.
    - rewrite {}/l in lnoo lpoo l_fin_num *.
      rewrite {}/S in Snoo lnoo lpoo l_fin_num *.
      rewrite {}/A in f_fin_num axA *.
      move: b ab {xb ndf lnoo lpoo l_fin_num f_fin_num Snoo fpoo axA} =>
            [[|] s|[//|]] ab /=.
      + exists (g ((a + s) / 2))%R, ((a + s) / 2)%R => //=.
        (*by rewrite /= in_itv/= !midf_lt.*) admit.
      + exists (g ((a + s) / 2))%R, ((a + s) / 2)%R => //=.
        by rewrite /= in_itv/= !(midf_lt, midf_le)// ltW.
      + exists (g (a + 1)%R), (a + 1)%R => //=.
(*        by rewrite in_itv/= andbT ltrDl.*) admit.
  rewrite fineK//; apply/eqP; rewrite eq_le; apply/andP; split; last first.
    apply: ereal_inf_le_tmp => _ /= [_ [m _] <-] <-.
    rewrite /g; case: ifPn => [/andP[am mx]|].
      rewrite fineK// ?f_fin_num//; first by rewrite axA// am ltW.
      exists m => //=.
(*      by rewrite in_itv/= -[X in _ && X]/(BLeft m < b)%O am/= (lt_trans _ xb).*)admit.
    rewrite negb_and -!leNgt => /orP[ma|xm].
      rewrite fineK//; first by rewrite f_fin_num ?inE.
      exists x => //=.
(*      by rewrite in_itv/= -[X in _ && X]/(BLeft x < b)%O ax xb.*) admit.
    exists x => /=.
(*      by rewrite in_itv/= -[X in _ && X]/(BLeft x < b)%O ax xb.*) admit.
    by rewrite fineK// f_fin_num ?inE.
  apply: le_ereal_inf_tmp=> /= y [m] /=.
  rewrite in_itv/= -[X in _ && X]/(BLeft m < b)%O => /andP[am mb] <-{y}.
  have [mx|xm] := ltP m x.
    apply: ereal_inf_lbound => /=; exists (fine (f m)); last first.
(*      by rewrite fineK// f_fin_num// axA// am (ltW mx).*) admit.
(*    by exists m; [rewrite in_itv/= am|rewrite /g am mx].*) admit.
  rewrite (@le_trans _ _ (f x))//; last first.
(*    by apply: ndf => //; rewrite in_itv//= ?ax ?am.*) admit.
  apply: ereal_inf_lbound => /=; exists (fine (f x)); last first.
    by rewrite fineK// f_fin_num ?inE.
(*  by exists x; [rewrite in_itv/= ax|rewrite /g ltxx andbF].*) admit.
suff: g x @[x --> a^'+] --> inf [set g x | x in [set` Interval (BLeft a) b]].
  apply: cvg_trans; apply: near_eq_cvg; near=> n.
  rewrite /g /=; case: ifPn => [//|].
  rewrite negb_and -!leNgt => /orP[na|xn].
    exfalso.
    move: na; rewrite leNgt => /negP; apply.
    by near: n; exact: nbhs_right_gt.
  suff nx : (n < x)%R by rewrite ltNge xn in nx.
  near: n; exists ((x - a) / 2)%R; first by rewrite /= divr_gt0// subr_gt0.
  move=> y /= /[swap] ay.
  rewrite ltr0_norm// ?subr_lt0// opprB ltrBlDr => /lt_le_trans; apply.
  by rewrite -lerBrDr ler_pdivrMr// ler_pMr// ?ler1n// subr_gt0.
(*apply: nondecreasing_at_right_cvgr2 => //.
- move=> m n; rewrite !in_itv/= -[X in _ && X]/(BLeft m < b)%O.
  rewrite -[X in _ -> _ && X -> _]/(BLeft n < b)%O.
  move=> /andP[am mb] /andP[an nb] mn.
  rewrite /g /=; case: ifPn => [/andP[_ mx]|].
    rewrite (lt_le_trans am mn) /=; have [nx|nn0] := ltP n x.
      rewrite fine_le ?f_fin_num ?ndf//; first by rewrite axA// am (ltW mx).
      by rewrite axA// (ltW nx) andbT (lt_le_trans am).
      by rewrite in_itv/= am.
      by rewrite in_itv/= an.
    rewrite fine_le ?f_fin_num//.
    + by rewrite axA// am (ltW (lt_le_trans mx _)).
    + by rewrite inE.
    + rewrite ndf//; last exact/ltW.
      by rewrite !in_itv/= am.
      by rewrite !in_itv/= ax.
  rewrite negb_and -!leNgt => /orP[|xm]; first by rewrite leNgt am.
  by rewrite (lt_le_trans am mn)/= ltNge (le_trans xm mn).
- exists (fine l) => /= _ [m _ <-]; rewrite /g /=.
  rewrite -lee_fin (fineK l_fin_num); apply: ereal_inf_lbound.
  case: ifPn => [/andP[am mn0]|].
    rewrite fineK//; last by rewrite f_fin_num// axA// am (ltW mn0).
    exists m => //=.
    by rewrite in_itv/= -[X in _ && X]/(BLeft m < b)%O am (lt_trans _ xb).
  rewrite negb_and -!leNgt => /orP[ma|xm].
    rewrite fineK//; first by exists x => //=; rewrite in_itv/= ax.
    by rewrite f_fin_num ?inE.
  by rewrite fineK// ?f_fin_num ?inE//; exists x => //=; rewrite in_itv/= ax.
Unshelve. all: by end_near. *) Abort.

End tmp.

(* TODO: move to lebesgue_measure.v *)
Lemma lebesgue_measureT {R : realType} : (@lebesgue_measure R) setT = +oo%E.
Proof. by rewrite -set_itvNyy lebesgue_measure_itv. Qed.

Lemma completed_lebesgue_measureE {R : realType} :
  (@completed_lebesgue_measure R) = (@lebesgue_measure R).
Proof. by []. Qed.

Lemma completed_lebesgue_measure_itv {R : realType} (i : interval R) :
  completed_lebesgue_measure ([set` i] : set R) =
  (if i.1 < i.2 then (i.2 : \bar R) - i.1 else 0)%E.
Proof.
transitivity (lebesgue_measure [set` i]); last first.
  by rewrite lebesgue_measure_itv.
by rewrite completed_lebesgue_measureE.
Qed.

Lemma completed_lebesgue_measureT {R : realType} :
  (@completed_lebesgue_measure R) setT = +oo%E.
Proof.
by rewrite -set_itvNyy completed_lebesgue_measure_itv.
Qed.

Lemma wlength_idfun_le {R : realType} : forall A, R.-ocitv.-measurable A ->
  ((@wlength R idfun) A <= ((wlength idfun)^*)%mu A)%E.
Proof.
move=> A mA; apply: le_ereal_inf_tmp => /= _ [F [mF AF] <-].
by apply: (wlength_sigma_subadditive idfun mF mA AF).
Qed.

Section outer_measureT.
Context {R : realType}.

(*
  ref:https://heil.math.gatech.edu/6337/spring11/section1.1.pdf
  Lemma 1.17
*)

Local Notation mu := (((wlength idfun)^*)%mu).

Lemma lee_addltyPr (x : \bar R) : reflect (forall y, y%:E <= x)%E (x == +oo%E).
Proof.
apply/(iffP idP) => [/eqP -> y|]; first by rewrite leey.
move: x => [x lex|//|]; last by move/(_ 0); rewrite leeNy_eq.
rewrite eq_le leey/= leNgt; apply/negP => xoo.
have := lex (x + 1); rewrite leNgt => /negP; apply.
by rewrite lte_fin ltrDl.
Qed.

Lemma outer_measureT : (mu setT = +oo%E :> \bar R).
Proof.
apply/eqP/lee_addltyPr => y /=.
have [->|y0] := eqVneq y 0; first exact: outer_measure_ge0.
apply: (@le_trans _ _ (mu (`] (- `|y|)%R, `|y|%R ]%classic : set R)))%E.
  apply: (@le_trans _ _ (wlength idfun `](- normr y)%R, (normr y)])).
    rewrite wlength_itv/= lte_fin gtrN ?normr_gt0// opprK.
    by rewrite -EFinD lee_fin -[leLHS]addr0 lerD// ler_norm.
  by apply: wlength_idfun_le => //; exists (- normr y, normr y).
by apply: le_outer_measure.
Qed.

End outer_measureT.

Section lebesgue_regularity_outer_inf.
Local Close Scope ereal_scope.
Context {R : realType}.
Notation mu := (@lebesgue_measure R).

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
- apply: le_ereal_inf_tmp => /= r /= [A [oA EA] <-{r}].
  apply: ereal_inf_le_tmp => _ /= [] S_ AS_ <-; exists S_ => //.
  move: AS_ => [mS_ AS_].
  by split; [exact: mS_|exact: (subset_trans EA)].
- apply/lee_addgt0Pr => /= e e0.
  have [U [oU EU /andP[UE UEe]]] := outer_regularity_outer0 E e0.
  apply: ge_ereal_inf => /=.
  exists (mu U) => //.
  by exists U.
Qed.

Lemma outer_regularity_outer0_near (E A : set R) :
 open A ->
 E `<=` A ->
 (mu E < mu A)%E ->
 \forall e \near 0^'+,
  exists U : set R, [/\ open U, E `<=` U, U `<=` A & (mu E <= mu U <= mu E + e%:E)%E].
Proof.
move=> oA EA mEA.
near=> e.
have [->|] := eqVneq (mu E) +oo%E.
  exists A; split => //.
  rewrite leey andbT.
Abort.
(*
-set_itv_infty_infty lebesgue_measure_itv.
rewrite -ltey -ge0_fin_numE; last exact: outer_measure_ge0.
  admit.
rewrite -ltey -ge0_fin_numE; last exact: outer_measure_ge0.
move=> /[dup] mEfin => /lb_ereal_inf_adherent.
set infE := ereal_inf _.
have e20 : 0 < e / 2 by rewrite divr_gt0.
move=> /(_ _ e20)[x [/= Q EQ <- muEoo]].
have [/= T [QT TA TQ]] : exists T : nat -> set R,
    [/\ (forall k, Q k `<=` interior (T k)),
       (forall k, T k `<=` A) &
    (forall k, mu (T k) <= mu (Q k) + (e / (2 ^+ k.+2))%:E)%E].
  have mQfin k : mu (Q k) \is a fin_num.
    rewrite ge0_fin_numE//.
    apply: (@le_lt_trans _ _ (\sum_(0 <= k <oo) wlength idfun (Q k)))%E.
      rewrite /mu/= /lebesgue_stieltjes_measure/= /measure_extension/=.
      rewrite measurable_mu_extE /=; last by move: EQ => [+ _]; exact.
      by rewrite (nneseriesD1 k) // leeDl// nneseries_ge0.
    by rewrite (lt_le_trans muEoo)// leey.
  have /choice[T /= TH] : forall k, exists T : set R,
      [/\ open T, (Q k) `<=` T, T `<=` A & (mu (T `\` Q k) < (e / 2 ^+ k.+2)%:E)%E].
    move=> k.
    have /ocitvP[->|] : ocitv (Q k) by move: EQ => /cover_measurable/(_ k).
      by exists set0; split=> //; rewrite setD0 measure0 exprS lte_fin divr_gt0.
    move=> [[Qkl Qkr] lr] ->.
    exists `]Qkl, Qkr + (e / 2 ^+ k.+3) [%classic; split => //=.
    - exact: interval_open.
    - move=> y/=; rewrite !in_itv/= => /andP[-> yQkr].
      by rewrite (le_lt_trans yQkr)// ltrDl// divr_gt0.
    - rewrite (_ : _ `\` _ = `]Qkr, Qkr + e / 2 ^+ k.+3[%classic); last first.
        apply/seteqP; split => [y|y]/=.
          rewrite !in_itv/= => -[/andP[-> yQKr /negP]].
            by rewrite -ltNge => -> /=.
          rewrite !in_itv/= => /andP[H1 ->].
          rewrite andbT (lt_trans lr)//=; split => //.
          by apply/negP; rewrite -ltNge.
      rewrite lebesgue_measure_itv/= lte_fin ltrDl// divr_gt0//.
      rewrite -EFinD addrAC subrr add0r lte_fin.
      by rewrite ltr_pM2l// -!exprVn exprSr ltr_pdivrMr// ltr_pMr// ltr1n.
  exists T => k.
    have [oTk QkTk _] := TH k.
    by apply: (subset_trans QkTk); rewrite -open_subsetE.
  rewrite -lee_subel_addl//.
  have [_ QkTk /ltW] := TH k.
  apply: le_trans.
  rewrite lee_subel_addl; last first.
    rewrite ge0_fin_numE//.
    have [_ _] := TH k => /lt_le_trans; apply.
    by rewrite leey.
  by rewrite -[in leLHS](setDKU QkTk) (le_trans (outer_measureU2 _ _ _))//= addeC.
pose U := \bigcup_k interior (T k).
have EU : E `<=` U.
  case: EQ => _ /subset_trans; apply.
  by apply: subset_bigcup => k _; exact: QT.
exists U; split => //.
- by apply: bigcup_open => i _; exact: open_interior. (* NB: should be interior_open *)
- apply/andP; split; first exact: le_outer_measure.
  rewrite (splitr e) EFinD addeA.
  apply: (@le_trans _ _ (\big[+%R/0%R]_(0 <= k <oo) mu (Q k) + (e / 2)%:E)%E); last first.
    rewrite leeD2r// ltW//.
    rewrite (le_lt_trans _ muEoo)// le_eqVlt; apply/orP; left; apply/eqP.
    apply: eq_eseriesr => k _.
    rewrite /mu/= /lebesgue_stieltjes_measure/= /measure_extension/=.
    by rewrite measurable_mu_extE//; case: EQ.
  apply: (@le_trans _ _ (\big[+%R/0%R]_(0 <= k <oo) mu (T k))).
    apply: (@le_trans _ _ (mu (\bigcup_k (T k)))).
      apply: le_outer_measure; apply: subset_bigcup => k _.
      exact: interior_subset.
    exact: outer_measure_sigma_subadditive.
  apply: le_trans; last first.
    by apply: epsilon_trick => //; rewrite ltW.
  apply: lee_nneseries => // k _//.
  rewrite -mulrA (_ : _ / _ = 1 / (2 ^+ k.+2))%R; last first.
    by rewrite -invfM// natrX -exprS mul1r.
  by rewrite mul1r; exact: TQ.
Qed.

Lemma lebesgue_regularity_outer_inf_restr (A E : set R) :
  E `<=` A -> (mu E < mu A)%E ->
  mu E = ereal_inf [set mu U | U in [set U | [/\ open U, E `<=` U & U `<=` A]]].
Proof.
move=> EA.
apply/eqP; rewrite eq_le; apply/andP; split.
- apply: lb_ereal_inf => /= r /= [B [oB EB BA] <-{r}].
  apply: le_ereal_inf => _ /= [] S_ BS_ <-; exists S_ => //.
  move: BS_ => [mS_ BS_].
  by split; [exact: mS_|exact: (subset_trans EB)].
- apply/lee_addgt0Pr => /= e e0.
  have [U [oU EU /andP[UE UEe]]] := outer_regularity_outer0 E e0.
  apply: ereal_inf_le => /=.
  exists (mu U) => //.
  exists U => //;split => //.
Qed.
*)
End lebesgue_regularity_outer_inf.

Section lebesgue_measurable.
Import MeasurableR.
Context {R : realType}.

Let mue := ((@wlength R idfun)^*)%mu.

Definition lebesgue_measurability (E : set R) :=
  forall eps : R, 0 < eps -> exists U, [/\ open U,
  E `<=` U & (mue (U `\` E) <= eps%:E)%E].

Lemma outer_measure0_measurable (A : set R) :
  mue A = 0 -> lebesgue_measurability A.
Proof.
move=> A0.
(*apply: caratheodory_implies_lebesgue_measurability.
(*apply: regularity_outer_lebesgue.*)
  by rewrite [ltLHS]A0.*)
move=> e e0.
have [U [oU AU]] := outer_regularity_outer0 A e0.
rewrite /lebesgue_measure /=.
rewrite /lebesgue_stieltjes_measure/=.
rewrite /measure_extension/=.
rewrite -/mue.
rewrite A0 add0e => /andP[mU0 mUe].
exists U; split => //.
rewrite (le_trans _ mUe)//.
apply: le_outer_measure.
exact: subDsetl.
Qed.

(* TODO: move *)
Lemma setD_bigcap T (A : set T) (F : (set T)^nat) :
  \bigcap_i F i `\` A = \bigcap_i (F i `\` A).
Proof.
apply/seteqP; split => [x [Fx Ax] k _|x FAx].
  by split => //; apply: Fx.
split; last by have [] := FAx 0%N Logic.I.
by move=> k _; have [] := FAx k Logic.I.
Qed.

Lemma bigcap1 T (F : (set T)^nat) : \bigcap_(i < 1) F i = F 0.
Proof.
apply/seteqP; split => [x H|x H k].
  exact: H.
by rewrite /= ltnS leqn0 => /eqP ->.
Qed.

(* NB: maybe duplicate lebesgue_regularity_outer *)
Lemma Gdelta_lebesgue_measurability_bounded (E : set R) : Gdelta E ->
  (mue E < +oo%E)%E ->
  lebesgue_measurability E.
Proof.
move=> [] B oB SB mE.
rewrite /lebesgue_measurability => _/posnumP[e] /=.
pose delta_0 (i : nat) : R := (2 ^+ i)^-1.
have delta_0_ge0 (i : nat) : 0 < (2 ^+ i)^-1 :> R by rewrite invr_gt0 exprn_gt0.
pose U_ (k : nat) := projT1 (cid (outer_regularity_outer0 E (delta_0_ge0 k))).
have oU_ k : open (U_ k).
  by rewrite /U_; case: cid => // x/= [].
have EU_ k : E `<=` U_ k.
  by rewrite /U_; case: cid => // x/= [].
have leU_ k : (mue E <= mue (U_ k) <= mue E + (2 ^- k)%:E)%E.
  by rewrite /U_; case: cid => // x/= [].
near \oo => k.
pose Uoo_trunc := \bigcap_(i < k.+1) (U_ i).
exists Uoo_trunc; split.
- exact: bigcap_open.
- exact: sub_bigcap.
- rewrite (_ : mue = lebesgue_measure)//.
  rewrite measureD//=.
    apply: bigcap_measurable.
      by exists 0%N.
    by move=> ? ?; apply: open_measurable.
    rewrite SB.
    apply: bigcap_measurable; first by exists 0%N.
    move=> ? ?.
    by apply: open_measurable.
    rewrite (@le_lt_trans _ _ (mue (U_ 0%N)))//.
      apply: le_outer_measure.
      apply: bigcap_inf.
      near: k.
      by exists 1%N.
    have /andP[_] := leU_ 0%N.
    move=> /le_lt_trans; apply.
    rewrite -exprVn expr0.
    by rewrite lte_add_pinfty// ltry.
  rewrite /Uoo_trunc.
  rewrite lee_subel_addl//.
  rewrite setIidr//.
    by apply: sub_bigcap.
  rewrite (@le_trans _ _ (mue (U_ k)))//.
    apply: le_outer_measure.
    by apply: bigcap_inf => /=.
  have /andP[_] := leU_ k.
  move=> /le_trans; apply.
  rewrite leeD2l// lee_fin -div1r.
  apply/ltW.
  by near: k; exact: near_infty_natSinv_expn_lt.
Unshelve. all: by end_near. Qed.

(* Theorem 1.36 in https://heil.math.gatech.edu/6337/spring11/section1.3.pdf *)
(* TODO: derive lebesgue_measurability from Gdelta *)
Lemma clebesgue_Gdelta_approximation (E : set R) :
  exists H : set _,
  [/\ Gdelta H, E `<=` H,
  mue E = mue H & lebesgue_measurability H].
Proof.
have [Eoo|] := eqVneq (mue E) +oo%E.
  exists setT; split => //; first exact: open_Gdelta openT.
  rewrite Eoo /mue outer_measureT; split => //.
  rewrite /lebesgue_measurability => e e0 /=.
  exists setT; split => //.
    exact: openT.
  by rewrite setDv /mue outer_measure0 lee_fin ltW.
rewrite -ltey -ge0_fin_numE; first exact: outer_measure_ge0.
move=> Efin.
pose delta_0 (i : nat) : R := (2 ^+ i.+1)^-1.
have delta_0_ge0 (i : nat) : 0 < (2 ^+ i.+1)^-1 :> R by rewrite invr_gt0 exprn_gt0.
pose U_ (k : nat) := projT1 (cid (outer_regularity_outer0 E (delta_0_ge0 k))).
have oU_ k : open (U_ k).
  by rewrite /U_; case: cid => // x/= [].
have EU_ k : E `<=` U_ k.
  by rewrite /U_; case: cid => // x/= [].
have leU_ k : (mue E <= mue (U_ k) <= mue E + (2 ^- k.+1)%:E)%E.
  by rewrite /U_; case: cid => // x/= [].
pose Uoo := \bigcap_i (U_ i).
exists Uoo; split.
- by exists U_.
- by apply: sub_bigcap.
- have H1 : forall k, (mue E <= mue Uoo <= mue E + (delta_0 k)%:E)%E.
  move=> k.
  apply/andP; split.
    apply: le_outer_measure.
    by apply: sub_bigcap.
  apply: (@le_trans _ _ (mue (U_ k))).
    apply: le_outer_measure.
    by apply: bigcap_inf.
  by have /andP[] := (leU_ k).
- apply/eqP; rewrite eq_le; apply/andP; split.
    apply: le_outer_measure.
    by apply: sub_bigcap.
  apply/lee_addgt0Pr => /= _/posnumP[e].
  rewrite /delta_0 in H1.
  near \oo => k.
  have Ek := H1 k.-1.
  move: Ek => /andP[EUoo UooE].
  rewrite (le_trans UooE)// leeD2l//.
  rewrite lee_fin.
  rewrite -exprVn.
  rewrite -div1r.
  rewrite expr_div_n expr1n.
  rewrite ltW//.
  rewrite prednK.
    by near: k; exists 1%N.
  near: k.
  by apply: near_infty_natSinv_expn_lt.
apply: Gdelta_lebesgue_measurability_bounded.
  rewrite /Gdelta.
  by exists U_.
rewrite (@le_lt_trans _ _ (mue (U_ 0%N)))//.
  apply: le_outer_measure.
  by apply: bigcap_inf.
have /andP[_] := leU_ 0%N.
move=> /le_lt_trans; apply.
rewrite lte_add_pinfty// ?ltry//.
by rewrite -ge0_fin_numE//.
Unshelve. all: by end_near. Qed.

Lemma lebesgue_measure_Gdelta_approx (Z : set R) :
  (mue Z < +oo)%E ->
  exists U : (set R)^nat, [/\ (lebesgue_measure (U 0%N) < +oo)%E,
    (forall k, Z `<=` U k), (forall k, open (U k)),
    {homo U : n m / (n <= m)%N >-> (m <= n)%O} &
    mue Z = mue (\bigcap_k U k)].
Proof.
move=> Zoo.
pose delta k := 2^-1 ^+ k :> R.
have delta_gt0 k : 0 < delta k by rewrite exprn_gt0.
pose Us : set (set R) := [set U | open U /\ Z `<=` U].
have mUfin : ereal_inf [set mue U | U in Us] \is a fin_num.
  by rewrite -lebesgue_regularity_outer_inf ge0_fin_numE.
have := fun k => (@exists2P _ _ _).1
  (@lb_ereal_inf_adherent _ [set mue U | U in Us] _ (delta_gt0 k) mUfin).
move/(@choice _ _ (fun k x => [set mue U | U in Us] x /\
     (x < ereal_inf [set mue U | U in Us] + (delta k)%:E)%E)).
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
  have /cvg_lim VIV :=
    @nonincreasing_cvg_measure _ _ _ lebesgue_measure V_ V0oo mV mIV niV.
  rewrite -[LHS]VIV//.
  apply: cvg_lim => //.
  apply: (@squeeze_cvge _ _ _ _ (cst (mue Z)) _ (fun n => mue Z + (delta n)%:E)%E).
  - apply: nearW => n/=; apply/andP; split.
      apply: le_outer_measure.
      move=> x Zx k/= _.
      exact: ZU.
    apply: (@le_trans _ _ (mue (U_ n))).
      rewrite le_outer_measure//.
      by apply: bigcap_inf => /=.
    have mueE : mue = lebesgue_measure by [].
    by rewrite mUe [X in X Z]mueE lebesgue_regularity_outer_inf ltW.
  - exact: cvg_cst.
  - rewrite -(adde0 (mue Z)).
    apply: cvgeD.
    + exact: fin_num_adde_defl.
    + by rewrite addr0; apply: cvg_cst.
    + by apply: cvg_EFin; [exact: nearW|exact: cvg_half].
Qed.

(*
  ref: https://heil.math.gatech.edu/6337/spring11/section1.2.pdf
  Definition 1.19 defines "Lebesgue measurable" as
  forall e>0, exists open U >= E s.t. |U\E|_e <= e
  the lemma below is the converse of lebesgue_regularity_outer
  (in lebesgue_measure.v)
  except that measurability is Lebesgue-measurability
  which we take here to be Caratheodory-measurability
*)

(*
  ref:https://heil.math.gatech.edu/6337/spring11/section1.2.pdf
  Lemma 1.21
*)

(* https://heil.math.gatech.edu/6337/spring11/section1.3.pdf *)
(* Theorem 1.37 (a) => (c) *)
Lemma lebesgue_measurability_decomp_Gdelta0 (X E : set R):
  open X -> E `<=` X -> lebesgue_measurability E ->
  exists (U_ : (set R)^nat) (Z : set R),
  [/\ (forall n, U_ n `<=` X /\ open (U_ n)),
    Z `<=` X,
    mue (U_ n) @[n --> \oo] --> mue E,
    mue Z = 0 &
     E = \bigcap_i U_ i `\` Z].
Proof.
move=> oX EX mE/=.
pose delta_0 i : R := (2 ^+ i.+1)^-1.
have delta_0_ge0 i : 0 < (2 ^+ i.+1)^-1 :> R by rewrite invr_gt0 exprn_gt0.
have /= := fun k => (mE _ (delta_0_ge0 k)).
move/choice => [S0 ] /all_and3 [oS0 ES0 mueS0E].
pose U0_ k := (S0 k `&` X).
pose U_ k := \bigcap_(i < k.+1) U0_ i; rewrite /= in U_.
have oU_ k : open (U_ k).
  by apply: bigcap_open => n; exact: openI.
have EU_ k : E `<=` U_ k.
  by apply: sub_bigcap => n/= nk; rewrite subsetI.
have leU_ k : (mue ((U_ k) `\` E) <= (2 ^- k.+1)%:E)%E.
  apply: (@le_trans _ _ (mue (U0_ k `\` E))).
    apply: le_outer_measure.
    by apply: setSD; apply: bigcap_inf => /=.
  apply: (@le_trans _ _ (mue (S0 k `\` E))) => //.
  apply: le_outer_measure.
  by apply: setSD; exact: subIsetl.
have UEcvg0 : mue (U_ i `\` E) @[i --> \oo] --> 0%E.
  apply: (@squeeze_cvge _ _ _ _ (cst 0) _ (fun k => (2 ^- k.+1)%:E)).
  - apply: nearW => n.
    by rewrite leU_ outer_measure_ge0.
   exact: cvg_cst.
  - rewrite (@cvg_shiftS (\bar R) (fun n => (2 ^- n)%:E)).
    apply: cvg_EFin; first by apply: nearW.
    rewrite /comp.
    under eq_cvg do rewrite -exprVn.
    apply: cvg_expr.
    rewrite gtr0_norm; first last.
      rewrite invr_lt1 //.
        exact: unitf_gt0.
      by rewrite ltr1n.
    by rewrite invr_gt0.
pose Z := \bigcap_i (U_ i) `\` E.
exists U_, Z; split.
- move=> n; split.
    rewrite /U_ bigcapIl //.
    by exists 0%N.
  rewrite /U_ bigcapIl; first by exists 0%N.
  by apply: openI => //; exact: bigcap_open.
- apply: (subset_trans (@subDsetl _ _ _)).
  under eq_bigcapr do (rewrite /U_ bigcapIl; first by exists 0%N).
  rewrite bigcapIl; first by exists 0%N.
  exact: subIsetr.
- have [Eoo|] := eqVneq (mue E) +oo%E.
    apply: cvg_near_cst.
    apply/nearW => n.
    apply/eqP; rewrite eq_le Eoo leey/= -Eoo.
    exact: le_outer_measure.
  rewrite -ltey => Elty.
  rewrite (_ : mue = completed_lebesgue_measure) //.
  rewrite (_ : _ E = completed_lebesgue_measure (\bigcap_i U0_ i)).
    rewrite -[LHS]add0e.
    have /cvg_lim <- // := UEcvg0.
    (* ? *)
    have -> : (limn (fun i : nat => mue (U_ i `\` E)) =
        mue (\bigcap_i (U_ i) `\` E)).
      apply/cvg_lim => //=.
      rewrite setD_bigcap.
      have := @nonincreasing_cvg_measure _ _ _ (@lebesgue_measure R) (fun i => U_ i `\` E).
      rewrite (_ : lebesgue_measure = mue)//.
      apply => //.
      + rewrite /U_ bigcap1.
        rewrite /U0_.
        rewrite setDE setIAC -setDE.
        rewrite (@le_lt_trans _ _ (mue (S0 0%N `\` E)))//.
          apply: le_outer_measure.
          exact: subIsetl.
        by rewrite (le_lt_trans (mueS0E _))// ltry.
      + move=> i.
        apply: measurableD.
          by apply: open_measurable.
        admit. (* measurable E *)
      + admit. (* measurable E *)
      + move=> m n mn.
        apply/subsetPset; apply: setSD => x H k h.
        apply: H => //.
        red.
        red in h.
        by rewrite (leq_trans h).
    admit.
  rewrite /U_.
  rewrite (cvg_shiftS (fun n => completed_lebesgue_measure (\bigcap_(i < n) U0_ i))).
  apply: (@cvg_measure_bigcap _ _ R completed_lebesgue_measure U0_).
    move=> /= n.
    apply: sub_caratheodory; apply: open_measurable.
      exact: openI.
    split => /=; first exact: sigma_algebra_measurable.
    by move=> A oA; rewrite RGenOpenSets.measurableE//=; exact: sub_sigma_algebra.
  apply: (@le_lt_trans _ _ (mue (S0 0))).
    apply: le_outer_measure.
    exact: subIsetl.
  apply: (@le_lt_trans _ _ (mue E + (delta_0 0)%:E)%E).
    rewrite -(setUIDK (S0 0%N) E).
    rewrite (le_trans (outer_measureU2 mue _ _))//.
    by rewrite setIidr // leeD2l.
  apply: lte_add_pinfty.
    exact: Elty.
  exact: ltey.
- apply/eqP.
  rewrite eq_sym eq_le; apply/andP; split.
    exact: outer_measure_ge0.
  move: (UEcvg0).
  move/cvg_lim => <- //.
  apply: lime_ge.
    by apply/cvg_ex; exists 0.
  apply: nearW => n.
  apply: le_outer_measure.
  apply: setSD.
  exact: bigcap_inf.
- rewrite setDD.
  rewrite eqEsubset; split.
    rewrite subsetI; split; last exact: subset_refl.
    apply: sub_bigcap => n _.
    exact: EU_.
  exact: subIsetr.
Unshelve. all: end_near. Abort.

End lebesgue_measurable.

Section lusinN_lebesgue_measure.
Context {R : realType}.
Local Notation mu := (@lebesgue_measure R).

Definition measurable_lusinN (A : set R) (f : R -> R) :=
  forall E, E `<=` A -> R.-open.-measurable E -> mu E = 0 ->
    mu (f @` E) = 0.

Definition lusinN (A : set R) (f : R -> R) :=
  forall E, E `<=` A -> mu E = 0 -> mu (f @` E) = 0.

Import MeasurableR.

(* NB: I am pretty sure we have already proved something like that somewhere... *)
(* "a measurable set is always contained in a G_delta-set having the same outer measure" (Ene, p.71, Remark 2.18.1) *)
Lemma null_approx (E : set R) : mu E = 0%E ->
  exists2 G, R.-open.-measurable G & E `<=` G /\ mu G = 0%E.
Proof.
move=> muE0.
have /choice[B hB] : forall n, exists B : (set R)^nat,
    [/\ forall k, R.-ocitv.-measurable (B k),
        measurable_cover E B &
        (\sum_(k <oo) wlength idfun (B k) < n.+1%:R^-1%:E)%E].
  move=> n.
  have : (mu E < n.+1%:R^-1%:E)%E by rewrite muE0 lte_fin invr_gt0.
  rewrite /mu/= /lebesgue_stieltjes_measure/= /measure_extension /mu_ext.
  move=> /ereal_inf_lt[_ [C + <-] hlt].
  rewrite /measurable_cover/= => -[hC1 hC2].
  exists C; split => //; split => // i.
  have := hC1 i.
  rewrite -RGenOpenSets.measurableE.
  rewrite /measurable/=.
  exact: sub_sigma_algebra.
have ocitv_mB n k : R.-ocitv.-measurable (B n k) by have [] := hB n.
have open_mB n k : lebesgue_display.-measurable (B n k).
   by have [_ [+ _] _] := hB n; exact.
have EUB n : E `<=` \bigcup_k B n k by have [_ [_ ?] _] := hB n.
have sumB n : (\sum_(k <oo) wlength idfun (B n k) < n.+1%:R^-1%:E)%E.
   by have [] := hB n.
have muB n k : mu (B n k) = wlength idfun (B n k).
  rewrite /mu/= /lebesgue_stieltjes_measure/= /measure_extension/=.
  by rewrite measurable_mu_extE.
have mU n : measurable (\bigcup_k B n k) by exact: bigcupT_measurable.
pose G := \bigcap_n \bigcup_k B n k.
have mG : measurable G by exact: bigcapT_measurable.
exists G => //; split; first by move=> x Ex n _; exact: EUB.
apply/eqP; rewrite eq_le measure_ge0 andbT.
apply/lee_addgt0Pr => e e0; rewrite add0e.
near \oo => N.
have /= Ne : N.+1%:R^-1 < (PosNum e0)%:num.
   by near: N; exact: near_infty_natSinv_lt.
have muGB : (mu G <= mu (\bigcup_k B N k))%E.
  by rewrite le_measure ?inE//; exact: bigcap_inf.
have muUB : (mu (\bigcup_k B N k) <= \sum_(k <oo) mu (B N k))%E.
  exact: measure_sigma_subadditive.
rewrite (le_trans muGB)// (le_trans muUB)//.
rewrite (eq_eseriesr (fun k _ => muB N k)).
by rewrite (le_trans (ltW (sumB N)))// lee_fin ltW.
Unshelve. all: by end_near. Qed.

(* Vasile Ene, Real Function - Current Topics, LNM 1603, Remark 2.18.1, p.71 *)
Lemma lusinNP (A : set R) f : R.-open.-measurable A ->
  measurable_lusinN A f <-> lusinN A f.
Proof.
move=> mA; split=> hf E EA.
- move=> /null_approx[H mH [EH H0]].
  have mAH : R.-open.-measurable (A `&` H) by exact: measurableI.
  have muAH : mu (A `&` H) = 0%E.
    by apply/eqP; rewrite eq_le measure_ge0 andbT -H0 le_measure ?inE//.
  apply/eqP; rewrite eq_le measure_ge0 andbT.
  rewrite -(hf _ (@subIsetl _ A H) mAH muAH).
  rewrite le_outer_measure//.
  apply: image_subset => x Ex.
  by split; [exact: EA | exact: EH].
- by move=> _; exact: hf EA.
Qed.

End lusinN_lebesgue_measure.

Definition preimages_gt1 {R: Type} (X : set R) (Y : set R) (f : R -> R) : set R :=
  Y `&` [set y | (* (X `&` f @^-1` [set y] !=set0) /\ *)
         ~ is_subset1 (X `&` f @^-1` [set y])].

Section preimages_gt1.
Context {R : realType}.

Lemma increasing_preimages_gt1T (X : set R) (f : R -> R) :
  {in X &, nondecreasing_fun f} ->
  {in (X `\` f @^-1` preimages_gt1 X [set: R] f)& , injective f}.
Proof.
move=> ndf.
move=> x y.
rewrite 2!inE => [[Xx + [Xy]]].
rewrite /preimages_gt1/=.
move/not_andP; rewrite not_notE.
rewrite orNp => /(_ Logic.I) Hx.
move/not_andP; rewrite not_notE.
rewrite orNp => /(_ Logic.I) Hy.
move=> fxfy.
apply/eqP.
rewrite eq_le.
rewrite 2!leNgt.
apply/andP; split.
- apply/negP => yx.
  move: fxfy.
  move/eqP; rewrite eq_le; move/andP => [+ fyfx].
  apply/negP; rewrite -ltNge.
  rewrite lt_neqAle; apply/andP; split => //.
  apply/negP; move/eqP => fxfy.
  move: yx.
  rewrite lt_neqAle => /andP[+ yx].
  move/negP.
  case.
  apply/eqP.
  apply/esym.
  by apply: (Hx x y); split.
- apply/negP => yx.
  move: fxfy.
  move/eqP; rewrite eq_le; move/andP => [+ fyfx].
  apply/negP; rewrite -ltNge.
  rewrite lt_neqAle; apply/andP; split => //.
  apply/negP; move/eqP => fxfy.
  move: yx.
  rewrite lt_neqAle => /andP[+ yx].
  move/negP.
  case.
  apply/eqP.
  by apply: (Hy x y); split.
Qed.

End preimages_gt1.

(* cannot make instance for now and maybe useless *)
(* Section total_variation_is_cumulative. *)
(* Variable (R : realType) (a b : R) (f : R -> R). *)
(* Variable (ab : a < b). *)
(* Variable (bvf : bounded_variation a b f). *)
(* Let TV := (fine \o total_variation a ^~ f). *)

(* Let TV_nd : {in `[a, b]&, {homo TV : x y / x <= y}}. *)
(* Proof. *)
(* by apply: TV_nondecreasing. *)
(* Qed. *)

(* Let TV_rc : {in `[a, b], right_continuous f}. *)
(* Proof. *)
(* move=>  *)
(* apply: total_variation_right_continuous. *)

(* HB.instance Definition _ := isCumulative.Build R TV TV_nd TV_rc. *)

(* End total_variation_is_cumulative. *)


(* PR https://github.com/math-comp/analysis/pull/1451 *)

Lemma discontinuityP1 {R : realType} (f : R -> R) (r : R) :
  discontinuity f r -> ~ {for r, continuous f}.
Proof.
rewrite /discontinuity => -[fl fr lr].
move=> /left_right_continuousP [fl' fr'].
have flr : f r = lim (f x @[x --> r^'-]).
  exact/esym/cvg_lim.
have frr : f r = lim (f x @[x --> r^'+]).
  exact/esym/cvg_lim.
move/cvg_ex : fl => [a fa].
have H1 : f r = a.
  exact: (cvg_unique _ fl' fa).
move/cvg_ex : fr => [b fb].
have H2 : f r = b.
  exact: (cvg_unique _ fr' fb).
by move: lr; rewrite -flr -frr eqxx.
Qed.

Lemma discontinuityP2 {R : realType} (f : R -> R) (a b : R) :
  {in `]a, b[ &, nondecreasing_fun f} ->
  forall r, r \in `]a, b[ ->
  ~ {for r, continuous f} ->
  discontinuity f r.
Proof.
move=> ndf r /[dup]rab.
rewrite in_itv/= => /andP[ar rb] ncfr.
have cvgl : cvg (f x @[x --> r^'-]).
  apply: nondecreasing_at_left_is_cvgr; near=> z.
    apply: (itv_sub_in2 _ ndf).
    apply: subset_itvW.
    near: z.
      exact: nbhs_left_ge.
    by rewrite ltW.
  exists (f r) => _ [x xzr <-].
  apply: ndf => //.
    apply: subset_itvW xzr.
    near: z.
      exact: nbhs_left_ge.
    by rewrite ltW.
  by move: xzr; rewrite /= in_itv/= => /andP[_ /ltW].
have cvgr : cvg (f x @[x --> r^'+]).
  admit.
split => //.
apply/negP => /eqP limrl.
apply: ncfr.
apply/left_right_continuousP.
split. (* f r = lim ... by squeeze *)
  admit.
admit.
Abort.

(* Section image_interval_contnuous. *)
(* Context {R : realType}. *)
(* Variables (a b : R). *)
(* Variable F : R -> R. *)
(* Hypothesis ndF : {in `[a, b] &, nondecreasing_fun F}. *)
(* Hypothesis cF : {within `[a, b], continuous F}. *)

(* Lemma image_interval_continuous : exists s : nat -> set R, *)
(*   (forall i, is_interval (s i)) /\ *)
(*   F @` `]a, b[ = \bigcup_i (s i). *)
(* Proof. *)
(* (* nondecreasing_continuous_image_itvoo *) *)

(* End image_interval_contnuous. *)

(* Section image_interval. *)
(* Context {R : realType}. *)
(* Variables (a b : R). *)
(* Variable F : R -> R. *)
(* Hypothesis ndF : {in `[a, b] &, nondecreasing_fun F}. *)

(* Lemma image_interval : exists s : nat -> set R, *)
(*   (forall i, is_interval (s i)) /\ *)
(*   F @` `]a, b[ = \bigcup_i (s i). *)
(* Proof. *)
(* (* split at discontinuities *) *)
(* pose Z := discontinuity F. *)
(* have := discontinuties_countable ndF. *)
(* move/countable_bijP => [N]. *)
(* move/card_set_bijP => /= [invindex bijinvindex]. *)
(* pose index := 'pinv_(fun => b) [set x | x \in `]a, b[ /\ discontinuity F x] invindex. *)
(* Abort. *)

(* End image_interval. *)

Lemma image_bigcup_disjoint T U (f : T -> U) I (D : set I)
   (F : I -> set T) :
  trivIset D F -> f @` (\bigcup_(i in D) F i) = \bigcup_(i in D) f @` F i.
Proof.
move=> DS.
apply/seteqP; split => [_ [x [i Di Six <-]]|_ [i Di [x Six <-]]].
  by exists i.
by exists x => //; exists i.
Qed.
