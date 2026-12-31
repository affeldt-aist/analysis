From HB Require Import structures.
From mathcomp Require Import boot order ssralg ssrnum ssrint interval.
From mathcomp Require Import interval_inference archimedean.
#[warning="-warn-library-file-internal-analysis"]
From mathcomp Require Import unstable.
From mathcomp Require Import boolp contra classical_sets functions.
From mathcomp Require Import cardinality set_interval.
From mathcomp Require Import reals topology normedtype sequences numfun.
From mathcomp Require Import bz_mathcomp_extra.

(**md**************************************************************************)
(* # Mesh theory                                                              *)
(*                                                                            *)
(* `mesh a b s`                                                               *)
(* : the mesh of the subdivision of the interval $[a, b]$, i.e., the max      *)
(* : of $|p_{i+1} - p_i|$ where $p$ is the list representing the subdivision  *)
(*                                                                            *)
(* `uniform_subdivision a b d`                                                *)
(* : $a + \frac{b - a}{d}, \ldots, a + \frac{(n-1)(b-a)}{d}, b$               *)
(*                                                                            *)
(******************************************************************************)

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(* TODO: move *)
Lemma bigmaxr_morph {R : realType} n (f : nat -> R) :
  \big[maxr/0]_(0 <= i < n) `|f i| =
  (\big[maxr/0%:nng]_(0 <= i < n) `|f i|%:nng)%:num.
Proof.
elim/big_ind2 : _ => //= x1 _ y1 _ -> ->.
rewrite !/maxr.
case: ifPn => x1y1; case: ifPn => // y1x1.
  by apply/eqP; rewrite eq_le (ltW x1y1) andbT leNgt.
by apply/eqP; rewrite eq_le andbC leNgt x1y1/= ltW.
Qed.

Section mesh_def.
Context {R : realType}.
Implicit Types (a : R) (f : R -> R) (s t : seq R) (x : R).

(* NB: We can use 0 as a default element because inside the definition the list
   is never addressed out-of-bounds. *)
Definition mesh a s : R :=
  let pnth := nth 0 (a :: s) in
  (\big[@maxr {nonneg R}/0%:nng]_(0 <= i < size s) `|pnth i.+1 - pnth i|%:nng)%:num.

End mesh_def.

Section mesh_lemmas.
Context {R : realType}.
Implicit Types (a : R) (f : R -> R) (s : seq R) (x : R).

Lemma mesh_ge0 a s : 0 <= mesh a s.
Proof. by rewrite /mesh. Qed.

Lemma mesh0 a : mesh a [::] = 0.
Proof.
by rewrite /mesh/= big_mkord big_ord0.
Qed.

Lemma mesh_seq1 a x : mesh a [:: x] = `|x - a|.
Proof.
rewrite /mesh big_nat1_id/=.
rewrite widen_itvE.
(* note: _%:num := num _ *)
rewrite num_max/=.
by rewrite max_l.
Qed.

Lemma mesh_cons a x s :
  mesh a (x :: s) = maxr `|x - a| (mesh x s).
Proof.
by rewrite /mesh -!bigmaxr_morph/= big_nat_recl.
Qed.

Lemma mesh_cat a s t :
  mesh a (s ++ t) = maxr (mesh a s) (mesh (last a s) t).
Proof.
elim: s a.
  by move=> ?; rewrite mesh0 max_r// mesh_ge0.
move=> s0 s1 IH a.
by rewrite !mesh_cons IH maxA.
Qed.

Lemma mesh_flatten a b (ss : seq (seq R)) :
  all (fun s => s != [::]) ss ->
  all (fun x => a <= x <= b) (flatten ss) ->
  sorted <=%R (flatten ss) ->
  mesh a (flatten ss) =
  \big[maxr/0%R]_(i < size ss)
    mesh
     (nth b [seq last b s | s <- [:: a] :: ss] i)
     (nth [::] ss i).
Proof.
elim: ss a.
  by move=> ?; rewrite mesh0 big_ord0.
move=> s.
case => //.
  rewrite /= => IH a.
  rewrite cats0 andbT => s0 abs ss.
  (* rewrite big_ord1. *)
  rewrite big_ord_recl big_ord0/= max_l//.
  exact: mesh_ge0.
move=> s' ss IH a/=.
move=> /andP[s0 /andP[s'0 ss0]].
rewrite all_cat => /andP[abs abss].
have last_s t : last t s = last 0 s.
  by apply: set_last_default; case: s s0 abs.
have : flatten (s' :: ss) != [::] by exact: cons_flatten_neq_nil.
move/(sorted_catP b s0) => [_ Hsorted2].
move/Hsorted2 => [sorted_s sorted_s'ss ls_hs'].
rewrite big_ord_recl/=.
  under eq_bigr do rewrite add0n.
rewrite -IH//.
- by rewrite /= s'0 ss0.
- move: abss => /=; rewrite !all_cat => /andP[abs' abss].
  apply/andP; split.
    apply/all_andbP; move/all_andbP/andP : abs' => [_ ->]; rewrite andbT.
    apply/(all_nthP b) => x xs'.
    apply: (le_trans ls_hs').
    rewrite head_flatten// -nth0.
    move: sorted_s'ss.
    move/cat_sorted2 => [+ _].
    move/le_sorted_leq_nth; apply => //.
    by rewrite inE; apply: leq_ltn_trans xs'.
- apply/all_andbP.
  move/all_andbP : abss => /andP[_ ->]//; rewrite andbT.
  apply/(all_nthP b) => x xs'.
  apply: (le_trans ls_hs').
  rewrite head_flatten// -nth0.
  have := sorted_s'ss => /=.
  have : flatten ss != [::].
    case: ss IH ss0 Hsorted2 sorted_s'ss ls_hs' xs' => //.
    move=> // hss ss _ /andP[ss0 _] _ _ _ _.
    exact: cons_flatten_neq_nil.
  move/(sorted_catP b s'0)=> -[_ H]; move/H => [sorted_s' sorted_ss ls'_hss].
  apply: (@le_trans _ _ (nth b s' (size s').-1)).
    move/le_sorted_leq_nth : sorted_s'; apply => //; rewrite inE.
      by move: s'0; case s'.
    by move: s'0; case s'.
  rewrite nth_last.
  apply: (le_trans ls'_hss).
  rewrite -nth0.
  move: sorted_ss.
  move/le_sorted_leq_nth; apply => //.
    by rewrite inE; apply: leq_ltn_trans xs'.
rewrite mesh_cat; congr (maxr _ (mesh _ _)).
apply: set_last_default.
by case: s s0 abs last_s Hsorted2 sorted_s ls_hs'.
Qed.

End mesh_lemmas.

Section uniform_subdivision_def.
Context {R : realType} (a b l : R).

Definition uniform_subdivision_nb := (truncn ((b - a) / l)).+1.

Definition uniform_subdivision_f i :=
  a + (b - a) * i.+1%:R / uniform_subdivision_nb%:R.

End uniform_subdivision_def.

HB.lock Definition uniform_subdivision {R : realType} (a b l : R) :=
  [tuple uniform_subdivision_f a b l i | i < uniform_subdivision_nb a b l].
Canonical locked_uniform_subdivision := Unlockable uniform_subdivision.unlock.

Section uniform_subdivision.
Context {R : realType} (a b l : R).

Lemma uniform_subdivision_nb_gt0 : (0 < uniform_subdivision_nb a b l)%N.
Proof. by []. Qed.

Lemma uniform_subdivision_f_gt : a < b -> a < uniform_subdivision_f a b l 0.
Proof.
move=> ab; rewrite /uniform_subdivision_f ltrDl mulr_gt0 ?mulr1 ?subr_gt0//.
by rewrite invr_gt0.
Qed.

Local Notation up := (uniform_subdivision a b l).

Lemma uniform_subdivision_gt0 : a < b -> 0 < l -> (0 < size up)%N.
Proof. by move=> ab l0; rewrite size_tuple uniform_subdivision_nb_gt0. Qed.

Lemma uniform_subdivision_mesh : a < b -> 0 < l -> mesh a up < l.
Proof.
move=> ab l0.
have : forall i : nat, (0 <= i < uniform_subdivision_nb a b l)%N ->
   `|(a :: up)`_i.+1 - (a :: up)`_ i|%:nng < NngNum (ltW l0).
  move=> i /andP[_ il]; rewrite -num_lt.
  rewrite !uniform_subdivision.unlock/=.
  rewrite nth_map_tuple//.
  case: i il => [_ /=|n].
    rewrite /uniform_subdivision_f mulr1 addrAC subrr add0r ger0_norm.
      by rewrite mulr_ge0// subr_ge0 ltW.
    by rewrite ltr_pdivrMr// mulrC -ltr_pdivrMr// truncnS_gt.
  rewrite ltnS => nbal.
  rewrite [X in _ - X](_ : _ = uniform_subdivision_f a b l n).
    rewrite -[LHS]/([tuple uniform_subdivision_f a b l i | i < uniform_subdivision_nb a b l]`_ n).
    by rewrite nth_map_tuple// ltnW// ltnS.
  rewrite opprD addrACA subrr add0r.
  rewrite -nat1r mulrDr mulrDl addrK mulr1.
  rewrite ger0_norm; first by rewrite mulr_ge0// subr_ge0 ltW.
  by rewrite ltr_pdivrMr// mulrC -ltr_pdivrMr// truncnS_gt.
have l0_nng : 0%:nng < NngNum (ltW l0) by rewrite -num_lt.
move/(bigmax_lt (iota 0 (size up - 0)) l0_nng).
rewrite -num_lt//.
apply: le_lt_trans.
rewrite /mesh num_le big_nat_cond.
apply: sub_bigmax => n; rewrite andbT => /andP[-> ]/leq_trans; apply.
by rewrite size_tuple.
Qed.

Lemma last_uniform_subdivision (d : R) : a < b -> 0 < l -> last d up = b.
Proof.
move=> ab l0.
rewrite (last_nth b).
rewrite -(@prednK (size _)) ?size_tuple//.
rewrite uniform_subdivision.unlock/=.
rewrite nth_map_tuple//.
rewrite /uniform_subdivision_f.
by rewrite -mulrA divff// mulr1 addrCA subrr addr0.
Qed.

Lemma path_uniform_subdivision : a < b -> 0 < l -> path <%R a up.
Proof.
move=> ab l0.
rewrite lt_path_pairwise.
apply/(pairwiseP 0) => i j; rewrite !inE size_tuple.
case: i j => [|i].
  case => // j _; rewrite ltnS => jl _.
  rewrite uniform_subdivision.unlock/=.
  rewrite nth_map_tuple// ltrDl.
  by rewrite divr_gt0 ?mulr_gt0 ?subr_gt0.
case => // j.
rewrite ltnS => il; rewrite ltnS => jl; rewrite ltnS => ij/=.
rewrite uniform_subdivision.unlock/=.
rewrite !nth_map_tuple//.
rewrite /uniform_subdivision_f ltrD2l ltr_pM2r ?invr_gt0// ltr_pM2l//.
  by rewrite subr_gt0.
by rewrite ltr_nat ltnS.
Qed.

Lemma sorted_uniform_subdivision : a < b -> 0 < l -> sorted <%R up.
Proof. by move=> ab l0; exact: path_sorted (path_uniform_subdivision ab l0). Qed.

Lemma lb_uniform_subdivision : a < b -> 0 < l -> forall x : R, x \in up -> a < x.
Proof.
move=> ab l0 /= x slp.
by have/lt_path_min/allP := path_uniform_subdivision ab l0; apply.
Qed.

Lemma head_uniform_subdivision d : a < b -> 0 < l -> a < head d up.
Proof.
move=> ab l0; apply: lb_uniform_subdivision => //.
rewrite -nth0; apply/mem_nth.
by rewrite uniform_subdivision_gt0.
Qed.

Lemma subdivision_uniform_subdivision : a < b -> 0 < l -> subdivision a b up.
Proof.
move=> ab l0.
split; last by rewrite last_uniform_subdivision.
exact: path_uniform_subdivision.
Qed.

End uniform_subdivision.
