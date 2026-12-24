From HB Require Import structures.
From mathcomp Require Import boot order interval_inference ssralg ssrnum.
From mathcomp Require Import ssrint interval archimedean.
From mathcomp Require Import boolp classical_sets functions.
From mathcomp Require Import reals constructive_ereal topology normedtype.
From mathcomp Require Import measure real_measure numfun realfun.
From mathcomp Require Import bz_analysis_extra absolute_continuity.

(**md**************************************************************************)
(* # Banach–Zarecki Theorem (lemma 8)                                         *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma ene8 {R : realType} a b (f : R -> R) : a < b ->
  bounded_variation a b f ->
  abs_cont a b (fine \o (total_variation a ^~ f)) -> abs_cont a b f.
Proof.
move=> ab BVf + e => /(_ e)[d ACf].
exists d => n B HB; have {ACf} := ACf n B HB.
move: HB => [B12Bab] tB sumBd sumfBe.
rewrite (le_lt_trans _ sumfBe)//; apply: ler_sum => /= i _.
have [B12] := B12Bab i (ltn_ord i).
move/(subset_neitv_oocc B12) => Bab.
have [aBi1 Bi2b] : a <= (B i).1 /\ (B i).2 <= b.
  split.
  - have /= := Bab (B i).1.
    by rewrite bound_itvE => /(_ (ltW B12))/itvP ->.
  - have /= := Bab (B i).2.
    by rewrite bound_itvE => /(_ (ltW B12))/itvP ->.
have bv1 : total_variation a (B i).1 f \is a fin_num.
  apply/(bounded_variationP f aBi1)/(@bounded_variationl _ _ _ b) => //.
  by rewrite (le_trans _ Bi2b)// ltW.
rewrite [leRHS]ger0_norm.
  rewrite subr_ge0 fine_le//.
    have aBi2 := (ltW (le_lt_trans aBi1 B12)).
    apply/(bounded_variationP f aBi2).
    exact/(@bounded_variationl _ _ _ b).
  apply: (@total_variation_nondecreasing _ _ b); rewrite ?ltW//.
    by rewrite in_itv/= aBi1/=; apply/ltW/(lt_le_trans B12 Bi2b).
  by rewrite in_itv/= Bi2b/= andbT; exact/ltW/(le_lt_trans aBi1 B12).
rewrite (total_variationD f aBi1 (ltW B12)) fineD; first exact: bv1.
  apply/(bounded_variationP f (ltW B12)).
  apply/(bounded_variationl (ltW B12) Bi2b).
  by apply: (bounded_variationr aBi1) => //; rewrite (le_trans _ Bi2b)// ltW.
rewrite addrAC subrr add0r -subr_ge0 -lee_fin EFinB fineK.
  apply/(bounded_variationP f (ltW B12)).
  apply/(bounded_variationl (ltW B12) Bi2b).
  by apply/(bounded_variationr aBi1 _ BVf); rewrite (le_trans _ Bi2b)// ltW.
by rewrite leeBrDr// add0e total_variation_ge// ltW.
Qed.
