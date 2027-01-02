(* mathcomp analysis (c) 2027 Inria and AIST. License: CeCILL-C.              *)
From HB Require Import structures.
From mathcomp Require Import boot order ssrAC algebra complex.
#[warning="-warn-library-file-internal-analysis"]
From mathcomp Require Import unstable.
From mathcomp Require Import unstable_complex boolp reals ereal derive.
From mathcomp Require Import classical_sets functions interval_inference.
From mathcomp Require Import topology normedtype sequences.

Attributes warn(note="This file is experimental.", cats="internal-analysis").

(**md**************************************************************************)
(* # Complex analysis                                                         *)
(*                                                                            *)
(* This file instruments the types `R[i]` and `Rcomplex R` to do analysis     *)
(* using complex numbers.                                                     *)
(*                                                                            *)
(* `HBcomplex`                                                                *)
(* : module that equips `R[i]` with structures of normed module,              *)
(* : uniform Z-module, and pointed type                                       *)
(*                                                                            *)
(* `HBRcomplex`                                                               *)
(* : module that equips `Rcomplex R` with MathComp-Analysis structures        *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory ComplexField Num.Def complex.
Import numFieldNormedType.Exports.

Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope complex_scope.

(* TODO: mv? *)
Lemma unif_continuous_cauchy {d} {R'} {T : pseudoMetricType d R'} {d'}
    {T' : pseudoMetricType d' R'} (F : set_system T) (f : T -> T') :
  Filter F -> cauchy F -> unif_continuous f -> cauchy (f x @[x --> F]).
Proof.
move=> FF /cauchy_ballP F_cauchy /unif_continuousP contf.
apply/cauchy_ballP => e /contf[r +] rfe => /F_cauchy.
by rewrite near_simpl; exact/filterS/rfe.
Qed.

(* TODO: mv? *)
Lemma cst_unif_continuous {d} {U : uniformType d} {d'} {V : uniformType d'}
  (f : U -> V) (c : V) : (forall x, f x = c) -> unif_continuous f.
Proof.
move=> fc s /entourage_refl sdiag; move: (@entourageT _ U); congr entourage.
by apply/seteqP ; split=> -[x y _] //= ; rewrite /map_pair 2!fc.
Qed.
Arguments cst_unif_continuous {_ _ _ _ _}.

(* TODO: mv? *)
Lemma eq_series {R : numFieldType} (f g : R^nat) (P : pred nat) m :
  (forall i, P i -> f i = g i) ->
  \big[+%R/0]_(m <= i <oo | P i) f i = \big[+%R/0]_(m <= i <oo | P i) g i.
Proof.
move=> efg; congr (lim _); apply/funext => k; congr (nbhs _ (_ @^-1` k)).
by apply/funext=> n ; apply/eq_bigr => /= i Pi; exact: efg.
Qed.

Module HBcomplex.
HB.instance Definition _ (R : rcfType) := NormedModule.copy R[i] R[i]^o.

HB.instance Definition _ (R : rcfType) := UniformZmodule.copy R[i] R[i]^o.
(*HB.instance Definition _ (R : rcfType) := UniformZmodule.copy (Rcomplex R) R[i].*)

HB.instance Definition _ (R : rcfType) := Pointed.copy (Rcomplex R) R[i].

End HBcomplex.

Section HBcomplex_theory.
Context {R : realType}.
Import HBcomplex.

Let realC : R -> R[i] := (fun r => r%:C).

Lemma continuous_realC : continuous realC.
Proof.
move=> x A /= [] r /[dup] /realC_gt0 Rer0 /gt0_realC rRe H; exists (Re r) => //.
by move=> z /= nz; apply: (H z%:C); rewrite /= -raddfB realC_norm rRe ltcR.
Qed.

End HBcomplex_theory.

Module Rcomplex_normedModType.
Section Rcomplex_normedModType.
Context {R : rcfType}.

Import HBcomplex.

HB.instance Definition _ := UniformZmodule.copy (Rcomplex R) R[i].

Local Definition ball_Rcomplex : Rcomplex R -> R -> set (Rcomplex R) :=
  ball_ (@Normc.normc R).

(* NB: beware that Re and complex.Re are not the same *)
Let entourage_RcomplexE : entourage = entourage_ ball_Rcomplex.
Proof.
rewrite entourage_nbhsE/= eqEsubset.
split; apply/subsetP => U; rewrite inE => -[].
  move=> V []/= e; rewrite ltcE => /andP[/eqP/= ei0 e0].
  have -> : e = (Re e)%:C by case: e ei0 {e0} => r i/= ->.
  move=> /subsetP eV /subsetP VU.
  rewrite inE; exists (Re e) => //.
  apply/subsetP => -[] a b; rewrite inE/= /ball/= => abe.
  by apply: VU; rewrite inE/=; apply: eV; rewrite inE/= add0r opprB ltcR.
move=> e/= e0 /subsetP eU.
rewrite inE; exists (ball_Rcomplex 0 e).
  exists e%:C; first by rewrite /= ltcR.
  by apply/subsetP => x; rewrite !inE/= ltcR.
apply/subsetP => x; rewrite inE/= inE /ball_Rcomplex/= add0r opprB => xe.
by apply: eU; rewrite inE.
Qed.

HB.instance Definition _ := Uniform_isPseudoMetric.Build _ R (Rcomplex R)
  ball_norm_center ball_norm_symmetric ball_norm_triangle entourage_RcomplexE.

HB.instance Definition _ :=
  NormedZmod_PseudoMetric_eq.Build _ R (Rcomplex R) erefl.

HB.instance Definition _ := isPseudoMetricNormedZmodule.Build _ _ (Rcomplex R).

Let normrZ_subproof (l : R) (x : Rcomplex R) : `|l *: x| = `|l| * `|x|.
Proof.
by case: x => ? ?; rewrite /normr/= !exprMn -mulrDr sqrtrM ?sqr_ge0// sqrtr_sqr.
Qed.

#[export] HB.instance Definition _ :=
  PseudoMetricNormedZmod_Lmodule_isNormedModule.Build _ R (Rcomplex R)
    normrZ_subproof.

Let vector_subproof : Vector.axiom 2 (Rcomplex R).
Proof.
exists (fun x => \row_(i < 2) [:: Re x; Im x]`_i).
  move=> r x y; apply/rowP => i /=; rewrite !mxE.
  by move: i => [] [|[|//]]/= i; rewrite raddfD/= linearZ.
apply: (@Bijective _ _ _ (fun v : 'rV_2 => v 0 0 +i* v 0 1)).
  by case=> x y; rewrite !mxE.
move=> v; apply/rowP => i; rewrite mxE/=.
by move: i => [] [|[|//]]/= i; congr (v 0 _); exact/val_inj.
Qed.

#[export] HB.instance Definition _ :=
  Lmodule_hasFinDim.Build R (Rcomplex R) vector_subproof.

End Rcomplex_normedModType.
End Rcomplex_normedModType.
HB.export Rcomplex_normedModType.

Section complex_unif_continuous.
Context {R : rcfType}.

Lemma Re_unif_continuous : unif_continuous (@Re R :> Rcomplex R -> R^o).
Proof.
apply/unif_continuousP => e e0; exists e => //=.
case=> /= z1 z2; apply: le_lt_trans.
rewrite -sqrtr_sqr [leRHS]normc_def_Rcomplex linearB ler_wsqrtr//.
by rewrite lerDl sqr_ge0.
Qed.

Lemma Re_continuous : continuous (@Re R :> Rcomplex R -> R^o).
Proof. exact/unif_continuous_continuous/Re_unif_continuous. Qed.

Lemma Im_unif_continuous : unif_continuous (@Im R :> Rcomplex R -> R^o).
Proof.
apply/unif_continuousP => e e0; exists e => //=.
case=> /= z1 z2; apply: le_lt_trans.
rewrite -sqrtr_sqr [leRHS]normc_def_Rcomplex (linearB (@Im R)) ler_wsqrtr//.
by rewrite lerDr sqr_ge0.
Qed.

Lemma Im_continuous : continuous (@Im R :> Rcomplex R -> R^o).
Proof. exact/unif_continuous_continuous/Im_unif_continuous. Qed.

End complex_unif_continuous.

Module HBRcomplex.
Section Rcomplex_hasFinDim.
Context {R : rcfType}.

Let vector_subproof : vector_axiom_def 2 (Rcomplex R).
Proof.
exists (fun z => \row_i if i == 0 then Re z else Im z).
  by move=> ? ? ?; apply/rowP => -[] [|[|//]] i; rewrite !mxE/= raddf/= linearZ.
exists (fun v : 'rV_2 => (v 0 0)%:C + 'i * (v 0 1)%:C)=> x.
  by rewrite !mxE -complexE.
by apply/rowP => -[] [|[|//]] i; rewrite !mxE/= !Monoid.simpm/= ?subr0 ?addr0;
  congr (x _ _); exact: val_inj.
Qed.

HB.instance Definition _ :=
  Lmodule_hasFinDim.Build R (Rcomplex R) vector_subproof.

End Rcomplex_hasFinDim.

Section Rcomplex_normed_module.
Context {R : realType}.

HB.instance Definition _ := @Lmodule_isNormed.Build R (Rcomplex R)
  (@Normc.normc R) (@ler_normD R _) (@normrZ _ _ (Rcomplex R))
  (@RcomplexNormc.eq0_normc R).

Let pseudo_metric_ball_norm_subproof :
  ball = ball_ (fun x : Rcomplex R => `| x | : R).
Proof. by do 2! apply/funext=> ?; apply/seteqP; split. Qed.

HB.instance Definition _ := NormedZmod_PseudoMetric_eq.Build _ R (Rcomplex R)
  pseudo_metric_ball_norm_subproof.

HB.instance Definition _ := MetricNormedZmod_ConvexTvs_isNormedModule.Build _ R
  (Rcomplex R) (@normrZ _ _ (Rcomplex R)).

End Rcomplex_normed_module.

Section Rcomplex_linear.
Context {R : realType}.

Let complex_linear_subproof F : linear (real_complex_def F : R^o -> Rcomplex R).
Proof. by move=> l x y ; rewrite /+%R/= addr0 mulr0. Qed.

HB.instance Definition _ F :=
  GRing.isLinear.Build _ _ _ _ _ (complex_linear_subproof F).

End Rcomplex_linear.

Section Rcomplex_linear_theory.
Context {R : realType}.

Lemma real_complex_unif_continuous :
  unif_continuous (fun x : R^o => x%:C : Rcomplex R).
Proof.
apply/unif_continuousP => e pos_e ; exists e ; first by [].
by case=> x y nearxy ; rewrite -ball_normE /= -(linearB) normc_real.
Qed.

Lemma real_complex_continuous : continuous (fun x : R^o => x%:C : Rcomplex R).
Proof. exact/unif_continuous_continuous/real_complex_unif_continuous. Qed.

Lemma mulcl_unif_continuous (l : Rcomplex R) : unif_continuous ( *%R l).
Proof.
have [->|l0] := eqVneq l 0.
  by apply: cst_unif_continuous=> x; rewrite mul0r.
apply/unif_continuousP => e e0; exists (e / `|l|).
  by rewrite divr_gt0// normr_gt0.
case=> x y/= xely; rewrite /ball/= -mulrBr [ltLHS]RcomplexNormc.normcM_Rcomplex.
have [->|xy] := eqVneq (x - y) 0; first by rewrite normr0 mulr0.
by rewrite -ltr_pdivlMl ?normr_gt0// mulrC.
Qed.

Lemma mulcl_continuous (l : Rcomplex R) : continuous ( *%R l).
Proof. exact/unif_continuous_continuous/mulcl_unif_continuous. Qed.

End Rcomplex_linear_theory.

(* NB: Cannot use cvgMl as it talks about the numFieldType topology (on R[i]).
   We would need a result in a theory of normed algebras
   (which does not seem to exist). We do it by hand. *)
Lemma cvgMcl {R : realType} {T} (F : set_system T) : Filter F ->
  forall (g : T -> Rcomplex R) (a b : Rcomplex R),
  g x @[x --> F] --> b -> a * g x @[x --> F] --> a * b.
Proof.
move=> FF g a b /cvg_comp; apply.
by apply: (cvg_fmap (@mulcl_continuous _ _ _)) => x; exact.
Qed.

Section Rcomplex_complete.
Context {R : realType}.

Let Rcomplex_cauchy_cvg (F : set_system (Rcomplex R)) :
  ProperFilter F -> cauchy F -> cvg F.
Proof.
move=> FF F_cauchy; apply/cvg_ex.
have /R_complete/cvg_ex[lRe cvg_Re_lRe] : cauchy (Re x @[x --> F]).
  exact/unif_continuous_cauchy/Re_unif_continuous.
have /R_complete/cvg_ex[lIm cvg_Im_lIm] : cauchy (Im x @[x --> F]).
  exact/unif_continuous_cauchy/Im_unif_continuous.
exists (lRe%:C + ('i : Rcomplex R) * lIm%:C : Rcomplex R).
have -> : nbhs F = (Re x)%:C + 'i * (Im x)%:C @[x --> F].
  by apply/funext => s ; congr nbhs ; apply/funext => z /= ; rewrite -complexE.
apply: cvgD.
  apply: cvg_comp; first exact: cvg_Re_lRe.
  by apply:(cvg_fmap (@real_complex_continuous _ _)) => x; exact.
apply: cvgMcl; apply: cvg_comp; first exact: cvg_Im_lIm.
by apply: (cvg_fmap (@real_complex_continuous _ _)) => x ; exact.
Qed.

HB.instance Definition _ := Uniform_isComplete.Build _ (Rcomplex R)
  Rcomplex_cauchy_cvg.

End Rcomplex_complete.

End HBRcomplex.
