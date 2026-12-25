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
From mathcomp Require Import measurable_realfun borel_hierarchy.
From mathcomp Require Import realfun exp derive bz_mathcomp_extra.

(**md**************************************************************************)
(* # Absolute Continuity                                                      *)
(*                                                                            *)
(* `abs_cont a b f`                                                           *)
(* : the function `f : R -> R` is absolutely continuous over `[a, b]`         *)
(*                                                                            *)
(* `abs_cont_order a b f`                                                     *)
(* : equivalent definition of `abs_cont` where the non-overlapping) intervals *)
(* : forming the subdivision are ordered                                      *)
(*                                                                            *)
(* `lusinN A f`                                                               *)
(* : the function `f : R -> R` satisfies the Lusin (N) condition over         *)
(* : `A : set R`                                                              *)
(*                                                                            *)
(* `measurable_lusinN A f`                                                    *)
(* : same as `lusinN` but assumes measurability of of the null set            *)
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

Lemma near_at_right_in_itv {R : realFieldType} [a b : R] :
  {in `[a, b[, forall y, \forall x \near y^'+, x \in `]a, b[}.
Proof.
move=> x; rewrite in_itv/= => /andP[ax xb].
near=> y; rewrite in_itv/=; apply/andP; split => //.
by rewrite (le_lt_trans ax).
Unshelve. all: by end_near. Qed.

End lim_set_lemmas.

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

(* TODO unused *)
Section locally_finite.
Context {d} {T : topologicalType d}.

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
  open E <-> (forall U, F U -> (@open _ (subspace U) E)).
Proof.
move=> ocF.
split.
- move=> oE U FU.
  have oU : open U by exact: (@open_coverT_open F).
  rewrite -open_setIS//.
  exact: openI => //.
- move=> oF.
  have {}oF : forall U : set T, F U -> (@open _ T (E `&` U)).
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
  closed E <-> (forall U, F U -> (@closed _ (subspace U) E)).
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
closed _ (subspace A) U = closed _ (subspace A) (A `&` U).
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
  (forall A : set T, F A -> closed _ T A) ->
  closed _ T (\bigcup_(A in F) A).
Proof.
move=> lF clF.
set UU := open_disj_set F.
have cover_UU : open_coverT UU.
  apply/open_coverTP.
  split; first by move=> + [].
  move=> x.
  have [A [+ finFA]] := lF x.
  rewrite nbhsE/= => -[U [oU Ux]] UA.
  exists U; split => //.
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

(*mu^*(A)=0 -> A satisfies caratheodory criterion

https://math.stackexchange.com/questions/2913728/complete-measures-and-complete-sigma-algebras*)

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
  exists d : {posnum R}, forall n (A B : R^nat),
    [/\ (forall i, (i < n)%N -> A i < B i /\ `]A i, B i[ `<=` `[a, b]),
        trivIset `I_n (fun i => `]A i, B i[%classic) &
        \sum_(k < n) (B k - A k) < d%:num] ->
        \sum_(k < n) `|f (B k) - f (A k)| < e%:num.

Definition ordered_itvs n (A B : R^nat) :=
  forall i j : 'I_n, (i < j)%N -> B i <= A j.

Definition abs_cont_order (a b : R) (f : R -> R) := forall e : {posnum R},
  exists d : {posnum R}, forall n (A B : R^nat),
    [/\ (forall i, (i < n)%N -> A i < B i /\ `]A i, B i[ `<=` `[a, b]),
        ordered_itvs n A B,
        trivIset `I_n (fun i => `]A i, B i[%classic) &
        \sum_(k < n) (B k - A k) < d%:num] ->
        \sum_(k < n) `|f (B k) - f (A k)| < e%:num.

End absolute_continuity_def.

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

Section abs_contP.
Context {R : realType}.

From mathcomp Require Import perm.

Lemma abs_contP (a b : R) (f : R -> R) :
  abs_cont a b f <-> abs_cont_order a b f.
Proof.
split=> [h e|h e].
  have {h}[d h] := h e.
  by exists d => n A B [BS B21 tB] Bd; exact: h.
have {h}[d h] := h e; exists d => n A B [BS tB Bd].
pose a_ := SeqOfItvs0.a_ A B n.
pose b_ := SeqOfItvs0.b_ A B n.
pose permg := SeqOfItvs0.permg A B n.
have -> : \sum_(k < n) `|f (B k) - f (A k)| =
          \sum_(k < n) `|f (b_ k) - f (a_ k)|.
  rewrite (reindex_onto permg permg^-1%g)//=.
    by move=> i _; rewrite permKV.
  apply/eq_big; first by move=> i; rewrite /= permK eqxx.
  by move=> i _; rewrite SeqOfItvs0.BpermgE SeqOfItvs0.ApermgE.
apply: h; split => //.
- move=> i ni; split.
    by apply: SeqOfItvs0.a_lt_b => // j jn; exact: (BS _ _).1.
  rewrite /a_ /b_ /SeqOfItvs0.a_ /SeqOfItvs0.b_; case: Bool.bool_dec => //= {}ni.
  rewrite /SeqOfItvs0.a_ /SeqOfItvs0.b_ord/=.
  exact: (BS _ _).2.
- by apply: SeqOfItvs0.ordered_itvs => // i /BS[].
- exact: SeqOfItvs0.sort_keep_trivIset.
- rewrite [ltLHS](_ : _ = \sum_(k < n) (B k - A k))//.
  rewrite [RHS](reindex_onto permg permg^-1%g)//=.
    by move=> i _; rewrite permKV.
  apply/eq_big; first by move=> i; rewrite /= permK eqxx.
  by move=> i _; rewrite SeqOfItvs0.BpermgE SeqOfItvs0.ApermgE.
Qed.

End abs_contP.

Section lusinN_lebesgue_measure.
Context {R : realType}.
Local Notation mu := (@lebesgue_measure R).

Definition lusinN (A : set R) (f : R -> R) :=
  forall E, E `<=` A -> mu E = 0 -> mu (f @` E) = 0.

Definition measurable_lusinN (A : set R) (f : R -> R) :=
  forall E, E `<=` A -> R.-open.-measurable E -> mu E = 0 ->
    mu (f @` E) = 0.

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
