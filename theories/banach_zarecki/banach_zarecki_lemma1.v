From HB Require Import structures.
From mathcomp Require Import boot order interval_inference ssralg ssrnum.
From mathcomp Require Import ssrint interval archimedean.
#[warning="-warn-library-file-internal-analysis"]
From mathcomp Require Import unstable.
From mathcomp Require Import boolp classical_sets functions.
From mathcomp Require Import reals topology normedtype.

(**md**************************************************************************)
(* # Banach–Zarecki Theorem (lemma 1)                                         *)
(*                                                                            *)
(* `preimages_gt1 X Y f`                                                      *)
(* : set of images that have more than one preimage                           *)
(* : `f` is regarded as the real function from set `X` to set `Y`.            *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Definition preimages_gt1 {R : Type} (X Y : set R) (f : R -> R) : set R :=
  Y `&` [set y | ~ is_subset1 (X `&` f @^-1` [set y])].

Section preimages_gt1.
Context {R : realType}.

(* TODO: not used *)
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

Section ene1.
Context {R : Type}.

Lemma ene1 (X : set R) (Y : set R) (f : R -> R) (I : pointedType)
    (X_ : I -> set R) :
    {homo f : x / X x >-> Y x} ->
    (forall i, X_ i `<=` X) ->
  (\bigcap_i (f @` X_ i)) `\` preimages_gt1 X Y f `<=` f @` (\bigcap_i X_ i) /\
  f @` (\bigcap_i X_ i) `<=` \bigcap_i (f @` X_ i).
Proof.
move=> fXY X_x; split; last first.
  (* TODO: lemma? *)
  move=> _/= [x fX_x] <- i _; exists x => //.
  exact: fX_x.
move=> y [bigcap_y fy01].
have Yy : Y y.
  have [x X_pointx <-] := bigcap_y point Logic.I.
  by apply: fXY; apply: X_x; exact: X_pointx.
have [x [Xx yfx x_unique]] :
    exists x, [/\ X x, y = f x & forall x', X x' -> y = f x' -> x' = x].
  move/not_andP : fy01=> [//|].
  move=> /contrapT y_unique.
  have [x Xx fxy] := bigcap_y (@point I) Logic.I.
  exists x; split=> //[| x' Xx' fxfx'].
    exact: (X_x point).
  apply: y_unique => //=; split => //.
  exact: (X_x point).
have X_f i : exists xi, X_ i xi /\ f xi = y.
  have [xi X_ixi <-] : (f @` X_ i) y by exact: bigcap_y.
  by exists xi.
exists x => // i _.
have [xi [X_ixi fxiy]] := X_f i.
have Xxi : X xi by apply: X_x; exact: X_ixi.
by rewrite -(x_unique _ Xxi (esym fxiy)).
Qed.

End ene1.
