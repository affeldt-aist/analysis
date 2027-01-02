(* mathcomp analysis (c) 2027 Inria and AIST. License: CeCILL-C.              *)
From HB Require Import structures.
From mathcomp Require Import boot order ssralg ssrint ssrnum matrix.
From mathcomp Require Import interval rat complex.
From mathcomp Require Import boolp reals ereal.
From mathcomp Require Import classical_sets functions topology.
From mathcomp Require Import normedtype landau sequences derive realfun.
From mathcomp Require Import sequences exp trigo unstable_complex
  complex_analysis.

Attributes warn(note="This file is experimental.", cats="internal-analysis").

(**md**************************************************************************)
(* # The complex exponential function                                         *)
(*                                                                            *)
(* This file is a tentative formalization of the complex exponential          *)
(* and of Euler's formula.                                                    *)
(*                                                                            *)
(* `expC_coeff n`                                                             *)
(* : the sequence of coefficients of the complex exponential                  *)
(*                                                                            *)
(* `complex_pseries f x`                                                      *)
(* : same as `[series f i * x ^+ i]_i`                                        *)
(* : `x` has type `Rcomplex R` and `f` has type `(Rcomplex R)^nat`            *)
(*                                                                            *)
(* `expC x`                                                                   *)
(* : same as `lim (series (expC_coeff x) @ \oo)`                              *)
(* : `expC` has type `Rcomplex R -> Rcomplex R`                               *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.
Import HBRcomplex.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope complex_scope.

Lemma lim_cvg_fmap d (T : ptopologicalType d) d' (T' : ptopologicalType d')
  (f : T -> T') (F : set_system T) : hausdorff_space T' -> ProperFilter F ->
  {for lim F, continuous f} -> cvg F -> lim (f x@[x --> F]) = f (lim F).
Proof. by move=> hsT' FF contf cvgF ; apply: cvg_lim => //; exact: cvg_fmap. Qed.

(* f does not need to be a homeomorphism. With the following conditions,
   it is a homeomorphism near the point, which is enough. *)
Lemma lim_fmap d (T : ptopologicalType d) d' (T' : ptopologicalType d')
  (f : T -> T') g (F : set_system T) : hausdorff_space T' -> ProperFilter F ->
  continuous f -> continuous g -> cancel f g -> f point = point ->
  lim (f x@[x --> F]) = f (lim F).
Proof.
move=> hsT' FF contf contg canfg fpoint ; rewrite {2}/lim/lim_in.
case: xgetP => /= [x ->| dvgF].
  apply: lim_cvg_fmap ; [by [] | exact: contf].
rewrite fpoint ; apply: dvgP => cvgfF ; apply/(dvgF (lim F))/cvg_ex.
exists (g (lim (f x @[x --> F]))).
have {1}-> : F = g (f x)@[x --> F].
  by congr (_ @[x --> F]) ; apply/funext=> x ; rewrite canfg.
apply: cvg_comp ; first exact cvgfF.
apply: cvg_fmap ; [exact: contg | by move=> x ; exact].
Qed.
Arguments lim_fmap {_ _ _ _ _} _ {_}.

Lemma limc_morph {R : realType} (F : set_system R) : ProperFilter F ->
  lim ((x%:C : Rcomplex R)@[x --> F]) = (lim F)%:C :> Rcomplex R.
Proof.
move=> FF ; apply: (lim_fmap (@complex.Re R : Rcomplex R -> R^o)) => //.
  exact: real_complex_continuous.
exact: Re_continuous.
Qed.

Definition expC_coeff (R : realFieldType) (x : Rcomplex R) :=
  [sequence x ^+ n / n`!%:R]_n.

Lemma is_cvg_series_expC_coeff {R : realType} (x : Rcomplex R) :
  cvgn (series (expC_coeff x)).
Proof.
apply: normed_cvg.
apply: (@near_series_squeeze_is_cvgn _ _ (expR_coeff `|x|)); first 2 last.
- exact: is_cvg_series_expR_coeff.
- by near=> n; exact: normr_ge0.
near=> n; rewrite /expC_coeff/= /expR_coeff/= RcomplexNormc.normcM_Rcomplex.
by rewrite normc_pown RcomplexNormc.normcV normc_nat.
Unshelve. all: by end_near. Qed.

Definition expC {R : realType} (x : Rcomplex R) : Rcomplex R :=
  lim (series (expC_coeff x) @ \oo).

Definition complex_pseries
    {R : realFieldType} (f : (Rcomplex R)^nat) (x : Rcomplex R) :=
  [series f i * x ^+ i]_i.

Lemma expC_pseries {R : realType} : expC =
  fun x : Rcomplex R => lim (complex_pseries (fun n => n`!%:R^-1) x @ \oo).
Proof.
apply/funext=> x; congr (limn (series _)); apply/funext => n/=.
by rewrite mulrC.
Qed.

Lemma expC_expR {R : realType} (x : R) :
  expC x%:C = (expR x)%:C :> (Rcomplex R).
Proof.
rewrite /expC /expR /series /expC_coeff /expR_coeff/=.
transitivity (\big[+%R/0]_(0 <= k <oo) ((x ^+ k / k`!%:R)%:C : Rcomplex R)).
  apply: (@eq_series (Rcomplex R)) => k _. (* TODO: this takes much time... *)
  rewrite rmorphM /= rmorphXn/= -natrc/= rmorphV//=.
  by rewrite unitfE/= pnatr_eq0 gt_eqF// ltEnat/= fact_gt0.
under eq_fun do rewrite -sumc_morph.
suff : (\sum_(0 <= k < n) x ^+ k / k`!%:R)%:C @[n --> \oo] -->
       ((\big[+%R/0]_(0 <= k <oo) (x ^+ k / k`!%:R))%:C : Rcomplex R).
  exact: (@cvg_lim _ (Rcomplex R)).
exact/(cvg_comp _ _ (is_cvg_series_expR_coeff _))/real_complex_continuous.
Qed.

Section euler.
Context {R : realType}.

Lemma expCi_Re (t : R) : complex.Re (expC ('i * t%:C)) = cos t.
Proof.
rewrite -[LHS]lim_cvg_fmap ; [by [] | exact: Re_continuous | |].
  exact: is_cvg_series_expC_coeff.
rewrite cosE -fmap_comp; congr (lim (_ @[x --> \oo])).
apply/funext => n; rewrite linear_sum/=; congr series.
apply/funext => i; rewrite /expC_coeff/= exprMn expri.
rewrite pownrc -natrc -[in LHS]mulrA divrc/=.
by rewrite mulr0 subr0 (mulrC (t ^+ i)) mulrA.
Qed.

Lemma expCi_Im (t : R) : complex.Im (expC ('i * t%:C)) = sin t.
Proof.
rewrite -[LHS]lim_cvg_fmap ; [by [] | exact: Im_continuous | |].
  exact: is_cvg_series_expC_coeff.
rewrite sinE -fmap_comp; congr (lim (_ @[x --> \oo])).
apply/funext => n; rewrite linear_sum/=; congr series.
apply/funext => i; rewrite /expC_coeff/= exprMn expri.
rewrite pownrc -natrc -[in LHS]mulrA divrc/= mulr0 add0r (mulrC (t ^+ i)) mulrA.
by have [/odd_halfK <-/=|_] := boolP (odd i); [rewrite doubleK|rewrite !mul0r].
Qed.

Lemma expCiE (t : R) : expC ('i * t%:C) = (cos t)%:C + 'i * (sin t)%:C.
Proof. by rewrite [LHS]complexE expCi_Re expCi_Im. Qed.

End euler.
