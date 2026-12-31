From mathcomp Require Import boot order interval_inference ssralg ssrnum.
From mathcomp Require Import ssrint rat interval archimedean perm finmap.
#[warning="-warn-library-file-internal-analysis"]
From mathcomp Require Import unstable.
From mathcomp Require Import boolp classical_sets functions contra cardinality.
From mathcomp Require Import reals convex topology normedtype ereal sequences.
From mathcomp Require Import derive measure numfun realfun real_measure.
From mathcomp Require Import borel_hierarchy bz_analysis_extra
  lebesgue_measure_extra merge_extra interleave.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Def Num.Theory.
Import numFieldNormedType.Exports.

Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Rsecond_countable.
Context {R : realType}.

Lemma oobasis_basis : basis (@oobasis R).
Proof.
split; first by move=> A [[a b]] _/= <-; exact: itv_open.
move=> r V; rewrite nbhsE/= => -[U [oU /mem_set Ur] UV].
have [a [b [_ [rB BU]]]] := open_subball_rat oU Ur.
exists (@ball _ _ R (ratr a) (ratr b)) => /=; last exact: subset_trans UV.
split; last exact/set_mem.
by exists (a - b, a + b)%R => //=; rewrite ball_itv raddfB/= raddfD.
Qed.

Lemma Rsecond_countable : @second_countable _ R.
Proof. by exists oobasis; [exact: oobasis_countable|exact: oobasis_basis]. Qed.

End Rsecond_countable.

Section merge_lemmas_eqType.
Context {T : eqType} {r : rel T}.
Implicit Types (s t : seq T) (x : T).

Lemma merge_neq0 s t :
  (s != [::]) || (t != [::]) -> merge r s t != [::].
Proof.
elim: t s => [s|t0 t1 ih s].
  by rewrite eqxx orbF merge0r.
move=> /orP[|_].
  by move: s => [//|s0 s1 _ /=]; case: ifPn.
by move: s => [//|s0 s1/=]; case: ifPn.
Qed.

End merge_lemmas_eqType.

Section merge_order.
Context {d} {T : orderType d}.
Implicit Types (a b x : T) (s : seq T).

Lemma merge1_max r s x : all (r ^~ x) s -> merge r s [:: x] = rcons s x.
Proof.
elim: s x => // s0 s1 /= ih x s0s1.
destruct s1 as [|s1 s2].
  by move/andP: s0s1 => [-> _].
case: ifPn.
  rewrite ih//.
  by have/andP[] := s0s1.
move/negP.
by have/andP[] := s0s1.
Qed.

End merge_order.

Section merge_lemmas_orderType.
Context {d} {T : orderType d}.
Implicit Types (a b : T) (s t : seq T).

Lemma all_merge1rr (s : seq T) (x : T) :
  all (<= x)%O s -> merge <=%O s [:: x] = rcons s x.
Proof.
elim: s => //= a s IH /andP[ax sx].
by rewrite ax IH.
Qed.

Lemma last_lt_merger_rcons a b s t :
  all (<= b)%O t -> last a (merge <%O (rcons s b) t) = b.
Proof.
elim: s t a.
  elim=> //.
  move=> y t IH a.
  rewrite (_ : all (<= b)%O (y :: t) = (y <= b)%O && (all (<= b)%O t))//.
  move=> /andP[yb tb].
  rewrite /= (le_gtF yb).
  exact: IH.
move=> s0 s1 IHs.
elim.
  by move=> a _; rewrite /= last_rcons.
move=> t0 t1 IHt a.
rewrite (_ : all (<= b)%O (t0 :: t1) = (t0 <= b)%O && (all (<= b)%O t1))//.
move=> /andP[t0b t1b].
rewrite /=.
case: ifP.
  move=> s0t0/=.
  by apply: IHs => //=; apply/andP; split.
move/negP/negP; rewrite -leNgt =>t0s0/=.
exact: IHt.
Qed.

Lemma lastr_lt_merge a b s t :
  s != [::] ->
  last a s = b ->
  (all (<= b)%O t) ->
  last a (merge <%O s t) = b.
Proof.
elim/last_ind: s => // s x IHs _.
rewrite last_rcons => xb.
move=> tb; rewrite last_lt_merger_rcons//.
by rewrite xb.
Qed.

End merge_lemmas_orderType.

Lemma path_merge d {R : orderType d} (a : R) s h :
  (a < h)%O ->
  path <%O a s -> path <=%O a (merge <%O s [:: h]).
Proof.
elim: s a h => [a h ah _/=|s0 s1 ih a h ah].
  by rewrite ltW// andbT.
rewrite /= => /andP[as0 s0s1].
case: ifPn => s0h /=.
  by rewrite (ltW as0)/= ih.
rewrite (ltW ah)/=.
rewrite leNgt/= s0h/=.
by apply: sub_path s0s1 => x y /ltW.
Qed.

Section variation_merge.
Context {R : realType}.
Implicit Types (f : R -> R) (s : seq R) (x : R).

Lemma merge_filter_undup_alter (s t : seq R) :
  sorted <%R t ->  sorted <%R s ->
  merge <%R s [seq x <- t | [pred x | x \notin s] x] = undup (merge <%R s t).
Proof.
elim: t s => //=.
  move=> s _.
  rewrite merge0r => sorteds.
  rewrite undup_id//.
  apply: sorted_uniq sorteds.
  exact: lt_trans.
  exact: ltxx.
move=> t0 t1 ih s.
elim: s t0 t1 ih => [t0 t1 ih t0t1 /= _|].
  rewrite ifN//.
    move/order_path_min : t0t1 => /(_ lt_trans)/allP t0t1.
    apply/negP => /t0t1.
    by rewrite ltxx.
  rewrite filter_predT undup_id//.
  move/path_sorted : t0t1 => /sorted_uniq; apply.
  exact: lt_trans.
  exact: ltxx.
move=> s0 s1 ih' t0 t1 ih t0t1 sorted_s.
rewrite inE negb_or.
case: ifPn.
  move=> /andP[t0s0 t0s1].
  rewrite /= -!/(merge <%R (s0 :: s1) _).
  have [{}t0s0|] := ltP s0 t0.
    rewrite /=.
    rewrite ifN.
      rewrite mem_merge mem_cat negb_or inE negb_or lt_eqF//=.
      apply/andP; split.
        move: sorted_s => /= => /order_path_min => /(_ lt_trans)/allP H.
        apply/negP => /H.
        by rewrite ltxx.
      move: t0t1 => /= => /order_path_min => /(_ lt_trans)/allP H.
      apply/negP => /H.
      by rewrite ltNge (ltW t0s0).
    congr cons.
    rewrite -ih'//.
    move: sorted_s => /=.
    exact: path_sorted.
    rewrite t0s1//.
    congr merge.
    congr cons.
    apply: eq_in_filter => y yt1.
    rewrite inE negb_or.
    rewrite andb_idl// => ys1.
    move: t0t1 => /= /order_path_min => /(_ lt_trans)/allP => /(_ _ yt1).
    move=> /(lt_trans t0s0) ?.
    by rewrite gt_eqF//.
    rewrite le_eqVlt (negbTE t0s0)/= => {}t0s0.
    rewrite ifN.
      rewrite mem_merge mem_cat !inE !negb_or lt_eqF//=.
    apply/andP; split.
      move: sorted_s => /= => /order_path_min => /(_ lt_trans)/allP H.
      apply/negP => /H.
      by rewrite ltNge (ltW t0s0).
    move: t0t1 => /= => /order_path_min => /(_ lt_trans)/allP H.
    apply/negP => /H.
    by rewrite ltxx.
    congr cons.
    apply: ih => //.
    move: t0t1 => /=.
    by move/path_sorted.
rewrite negb_and !negbK => /predU1P[?|].
  subst t0.
  rewrite /=.
  rewrite /= -!/(merge <%R (s0 :: s1) _).
  rewrite ltxx/= ifT.
    by rewrite mem_merge !inE eqxx.
  rewrite ih//.
  move: t0t1 => /=.
  by apply: path_sorted.
move=> t0s1.
rewrite /= -!/(merge <%R (s0 :: s1) _).
rewrite ifT.
  move: sorted_s => /= => /order_path_min => /(_ lt_trans)/allP.
  by apply.
rewrite /=.
rewrite ifN.
  rewrite mem_merge mem_cat negb_or !inE negb_or.
  apply/and3P; split.
  move: sorted_s => /= => /order_path_min => /(_ lt_trans)/allP H.
  apply/negP => /H.
  by rewrite ltxx.
  rewrite lt_eqF//.
  move: sorted_s => /= => /order_path_min => /(_ lt_trans)/allP.
  exact.
  apply/negP => H.
  move: t0t1 => /order_path_min => /(_ lt_trans)/allP => /(_ _ H) t0s0.
  move: sorted_s => /= => /order_path_min => /(_ lt_trans)/allP => /(_ _ t0s1).
  by rewrite ltNge (ltW t0s0).
rewrite ih//.
  by move: t0t1 => /=; exact: path_sorted.
  transitivity (s0 :: undup (merge <%R s1 t1)).
    rewrite merger_cons//=; last first.
      rewrite mem_merge mem_cat ifN//.
      rewrite negb_or; apply/andP; split.
        move: sorted_s => /= /order_path_min => /(_ lt_trans)/allP H.
        apply/negP => /H.
        by rewrite ltxx.
      move: t0t1 => /= /order_path_min => /(_ lt_trans)/allP H.
      apply/negP => /H => t0s0.
      move: sorted_s => /= /order_path_min => /(_ lt_trans)/allP.
      move/(_ _ t0s1).
      by rewrite ltNge (ltW t0s0).
    apply/allP => x xt1.
    move: sorted_s => /= /order_path_min => /(_ lt_trans)/allP.
    move/(_ _ t0s1) => /lt_le_trans; apply.
    move: t0t1 => /= /order_path_min => /(_ lt_trans)/allP /(_ _ xt1).
    by move/ltW.
congr cons.
rewrite -ih//.
by move: t0t1 => /=; apply: path_sorted.
by move: sorted_s => /=; apply: path_sorted.
rewrite -ih'//.
by move: sorted_s => /=; apply: path_sorted.
rewrite t0s1//=.
Qed.

End variation_merge.

Lemma lt_merge_lrcons {R : realDomainType} (s t : seq R) (b : R) :
   all (<=%R ^~ b) t -> merge <%R (rcons s b) t = rcons (merge <%R s t) b.
Proof.
elim: t s b; first by move=> ? ?; rewrite 2!merge0r.
move=> + + + s; elim: s => [t0 t1 IH b|s0 s1 IHs t0 t1 IHt b].
  rewrite [all _ _]/= [rcons _ _]/= [merge _ [::] _]/= => /andP[t0b t1b].
  rewrite merge_step ifN; first by rewrite -leNgt.
  have -> : [:: b] = rcons [::] b by []; by rewrite IH.
rewrite [all _ _]/= => /andP[t0b t1b].
rewrite rcons_cons 2!merge_step.
case: ifPn; by [rewrite IHs//= t0b t1b|rewrite -rcons_cons IHt].
Qed.

Lemma all_ge_merge1r {R : realDomainType} (t : seq R) (b : R) :
  all (<=%R ^~ b) t -> merge <=%R t [:: b] = rcons t b.
Proof.
elim: t => //.
move=> t0 t1 IH /=/andP[t0b t1b]/=.
by rewrite ifT ?IH.
Qed.

Lemma all_gt_merge1r {R : realDomainType} (t : seq R) (b : R) :
  all (<%R ^~ b) t -> merge <%R t [:: b] = rcons t b.
Proof.
elim: t => //.
move=> t0 t1 IH /=/andP[t0b t1b]/=.
by rewrite ifT ?IH.
Qed.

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

Lemma GdeltaIr {d} {T : topologicalType d} (U S : set T) : open U ->
  Gdelta S -> Gdelta (U `&` S).
Proof.
move=> oU [V_ oV {S}->]; exists (fun n => if n == 0 then U else V_ n.-1).
- by case.
- by rewrite [RHS](bigcap_splitn 1)/= big_ord1.
Qed.

Lemma GdeltaIl {d} {T : topologicalType d} (U S : set T) : open U ->
  Gdelta S -> Gdelta (S `&` U).
Proof. by move=> oU GS; rewrite setIC; exact: GdeltaIr. Qed.

Lemma reshape_index_cons {T} i (x : seq T) (sh : seq (seq T)) :
  (i < size x)%N -> reshape_index (shape (x :: sh)) i = 0%N.
Proof.
move=> ix.
rewrite /reshape_index/= ifT//.
Qed.

Lemma nth_flatten_bounds {R : eqType} (ss : seq (seq R)) i
    (r := reshape_index (shape ss) i)
    (c := reshape_offset (shape ss) i) :
  (i < size (flatten ss))%N ->
  (r < size ss)%N /\ (c < size (nth [::] ss r))%N.
Proof.
rewrite size_flatten => H; split.
  rewrite /r -(size_map size).
  exact: reshape_indexP.
rewrite -nth_shape.
exact: reshape_offsetP.
Qed.

Lemma nth_flatten_interleaveE {R : realType}
    (d : R) (s t : seq (seq R)) i
    (r := reshape_index (shape (interleave s t)) i)
    (c := reshape_offset (shape (interleave s t)) i) :
  size s = size t ->
  nth d (flatten (interleave s t)) i =
    if odd r then
      nth d (nth [::] t r./2) c
    else
      nth d (nth [::] s r./2) c.
Proof.
move=> st.
rewrite nth_flatten (nth_interleaveE [::]) -/r -/c.
case: ifP.
  by case: ifP.
move/negP/negP; rewrite -leqNgt.
rewrite size_interleave => str.
case: ifP; rewrite !nth_default => //; apply: leq_trans (half_leq str).
  by rewrite doubleK st minnn.
by rewrite doubleK st minnn.
Qed.

Section all2_nthP.
Context {S T : eqType}.
Implicit Types (a : S -> T -> bool).
Implicit Types (s : seq S) (t : seq T).

Lemma all2_nthP a s t (ds : S) (dt : T) :
reflect (size s = size t /\
  (forall i : nat, (i < size (zip s t))%N -> a (nth ds s i) (nth dt t i)))
 (all2 a s t).
Proof.
rewrite all2E.
case st : (size s == size t) => /=; last first.
  apply: ReflectF.
  apply/not_andP; left.
  by move/eqP : st.
apply: (@iffP _ _ _ (all_nthP (ds, dt))) => [H|[st' H]].
  split.
    by apply/eqP.
  move=> i /H.
  by rewrite nth_zip => //; apply/eqP.
move=> i /H.
by rewrite nth_zip.
Qed.

Lemma all2_predC a s t :
  all2 (curry (predC (uncurry a))) s t =
      (size s == size t) && ~~ has (uncurry a) (zip s t).
Proof.
elim: s t.
  case => //.
move=> s0 s1 IH.
case => //= t0 t1.
by rewrite IH eqSS negb_or andbCA.
Qed.

End all2_nthP.

Section count2.
Context {S T : Type}.
Implicit Types (a : S -> T -> bool).
Implicit Types (s : seq S) (t : seq T).

Fixpoint count2 a s t : nat :=
  if s is x :: s' then
    if t is y :: t' then
         a x y + count2 a s' t' else 0 else 0.

Lemma eq_count2 a1 a2 : a1 =2 a2 -> count2 a1 =2 count2 a2.
Proof.
move=> a12 s t.
elim: s t => // s0 s1 IH.
by case => //= t0 t1; rewrite a12 IH.
Qed.

Lemma count2_le_minn a s t :
  (count2 a s t <= minn (size s) (size t))%N.
Proof.
elim: s t => [|x s IH] [|y t] //=.
case: (a x y) => /=.
- by rewrite minnSS; exact: IH t.
- rewrite minnSS.
  exact: leq_trans (IH t) (leqnSn _).
Qed.

Lemma all2_count2 a s t :
  all2 a s t =
    (size s == size t) &&
    (count2 a s t == minn (size s) (size t)).
Proof.
elim: s t => [|x s IH] [|y t] //=.
rewrite minnSS.
case: (a x y) => /=.
  by rewrite IH.
case: ((size s).+1 == (size t).+1) => //=; rewrite add0n.
apply: esym; apply: ltn_eqF.
rewrite ltnS.
exact: (count2_le_minn a s t).
Qed.

Lemma eq_all2 a1 a2 :
  a1 =2 a2 -> all2 a1 =2 all2 a2.
Proof.
by move=> Ea s t; rewrite !all2_count2 (eq_count2 Ea).
Qed.

End count2.

Section disj_seq_lemmas.
Implicit Types (T : eqType) (R : realDomainType).

Lemma predCr_disj_seq {R} (s : seq R) (P : pred R) :
  disj_seq [seq x <- s | P x] [seq x <- s | predC P x].
Proof.
apply/disj_seq_allP/allP => x.
rewrite 2!mem_filter => /andP[/=/negP NPx xs].
by apply/nandP; left; apply/negP.
Qed.

Lemma predCl_disj_seq {R} (s : seq R) (P : pred R) :
  disj_seq [seq x <- s | predC P x] [seq x <- s | P x].
Proof. by rewrite disj_seq_sym; exact: predCr_disj_seq. Qed.

End disj_seq_lemmas.

(* unlike subseq, disj_seq s t is true when s and t is disjoint as sets,
   not that each one be not a subseq of the other.
   i.e. disj_seq [:: a; a; b] [:: a; b; b] is false although
~ (subseq [:: a; a; b] [:: a; b; b] \/ subseq [:: a; b; b] [:: a; a; b]) is true *)
Example subseqNdisj_seq {T : eqType} :
let disj_seq' s t := ~~ (subseq s t || subseq t s) in
  forall a b : T, a != b ->
   let s := [:: a; a; b] in
   let t := [:: a; b; b] in
  disj_seq' s t /\ ~ disj_seq s t.
Proof.
move=> disj_seq' a b ab s t.
split.
- apply/norP; split.
  + by rewrite /= eqxx ?ifF ?ifF//; exact/negbTE.
  + rewrite /= eqxx ifF; first by rewrite eq_sym; exact/negbTE.
    by rewrite eqxx.
- rewrite /disj_seq disj_set2E; apply/negP.
  apply/set0P.
  by exists a => /=; split; exact: mem_head.
Qed.

Lemma open_itvbb {R : realType} (b0 b1 : bool) (x y : R) :
  open [set` (Interval (BSide b0 x) (BSide b1 y))] =
   (~~ b0 && b1) || (y < x ?<= if ~~ b0 || b1).
Proof.
have e20 (e : R) (e0 : 0 < e) : 0 < e / 2 by rewrite divr_gt0.
have e2e (e : R) (e0 : 0 < e) : e / 2 < e.
  by rewrite {2}(splitr e) ltrDr (e20 _ e0).
have e40 (e : R) (e0 : 0 < e) : 0 < e / 2^+2 by rewrite divr_gt0.
have e42 (e : R) (e0 : 0 < e) : e / 2 ^+ 2 < e / 2.
  rewrite expr2 invfM mulrA.
  rewrite gtr_pMr//; first exact: e20.
  rewrite invf_lt1//.
  by rewrite (_ : 1 = 1%:R)// ltr_nat.
case: b0; case: b1 => //=; rewrite ?orbF ?orbT.
- rewrite propeqE; split; last first.
    move=> yx.
    by rewrite set_itv_ge// bnd_simp -leNgt.
  apply: contraPP.
  move/negP; rewrite -ltNge => xy.
  move/open_itvoo_subset.
  move/(_ x).
  rewrite /= in_itv/= xy lexx/= => /(_ isT).
  move=> [e /= e0].
  move/(_ (e / 2)) => /=.
  rewrite sub0r normrN gtr0_norm ?e20// e2e// => /(_ isT isT).
  move/(_ (x - e / (2^+2))) => /=.
  have sub_itv : x - e / 2 ^+ 2 \in `]x - e / 2, x + e / 2[.
    rewrite in_itv/=; apply/andP; split.
      by rewrite ler_ltB// e42//.
    rewrite ltrD2l.
    apply: (lt_trans _ (e42 _ e0)).
    by rewrite gtrN ?e40.
  move/(_ sub_itv).
  rewrite in_itv/=.
  apply/negP.
  rewrite negb_and; apply/orP; left.
  rewrite -ltNge.
  by rewrite gtrBl e40.
- rewrite propeqE; split; last first.
    by move=> yx; rewrite set_itv_ge// bnd_simp -ltNge.
  apply: contraPP; move/negP; rewrite -leNgt => xy.
  move/open_itvoo_subset.
  move/(_ x).
  rewrite /= in_itv/= xy lexx/= => /(_ isT).
  move=> [e /= e0].
  move/(_ (e / 2)) => /=.
  rewrite sub0r normrN gtr0_norm ?e20// e2e// => /(_ isT isT).
  move/(_ (x - e / (2^+2))) => /=.
  have sub_itv : x - e / 2 ^+ 2 \in `]x - e / 2, x + e / 2[.
    rewrite in_itv/=; apply/andP; split.
      by rewrite ler_ltB//  e42//.
    rewrite ltrD2l.
    apply: (lt_trans _ (e42 _ e0)).
    by rewrite gtrN ?e40.
  move/(_ sub_itv).
  rewrite in_itv/=.
  apply/negP.
  rewrite negb_and; apply/orP; left.
  rewrite -ltNge.
  by rewrite gtrBl e40.
- by rewrite propeqE; split.
- rewrite propeqE; split; last first.
    by move=> yx; rewrite set_itv_ge// bnd_simp -leNgt.
  apply: contraPP; move/negP; rewrite -ltNge => xy.
  move/open_itvoo_subset.
  move/(_ y).
  rewrite /= in_itv/= xy lexx/= => /(_ isT).
  move=> [e /= e0].
  move/(_ (e / 2)) => /=.
  rewrite sub0r normrN gtr0_norm ?e20// e2e// => /(_ isT isT).
  move/(_ (y + e / (2^+2))) => /=.
  have sub_itv : y + e / 2 ^+ 2 \in `]y - e / 2, y + e / 2[.
    rewrite in_itv/=; apply/andP; split.
      rewrite ler_ltD//.
      apply: (lt_trans _ (e40 _ e0)).
      by rewrite ltrNl oppr0 e20.
    by rewrite ltrD2l e42.
  move/(_ sub_itv).
  rewrite in_itv/=.
  apply/negP.
  rewrite negb_and; apply/orP; right.
  rewrite -ltNge.
  by rewrite ltrDl e40.
Qed.

Lemma open_itvby {R : realType} (b0 : bool) (x : R) :
  open [set` (Interval (BSide b0 x) +oo%O)] = ~~ b0.
Proof.
have e20 (e : R) (e0 : 0 < e) : 0 < e / 2 by rewrite divr_gt0.
have e2e (e : R) (e0 : 0 < e) : e / 2 < e.
  by rewrite {2}(splitr e) ltrDr (e20 _ e0).
have e40 (e : R) (e0 : 0 < e) : 0 < e / 2^+2 by rewrite divr_gt0.
have e42 (e : R) (e0 : 0 < e) : e / 2 ^+ 2 < e / 2.
  rewrite expr2 invfM mulrA.
  rewrite gtr_pMr//; first exact: e20.
  rewrite invf_lt1//.
  by rewrite (_ : 1 = 1%:R)// ltr_nat.
case: b0 => /=.
- rewrite propeqE; split => //.
  rewrite falseE.
  move/open_itvoo_subset.
  move/(_ x).
  rewrite /= in_itv/= lexx/= => /(_ isT).
  move=> [e /= e0].
  move/(_ (e / 2)) => /=.
  rewrite sub0r normrN gtr0_norm ?e20// e2e// => /(_ isT isT).
  move/(_ (x - e / (2^+2))) => /=.
  have sub_itv : x - e / 2 ^+ 2 \in `]x - e / 2, x + e / 2[.
    rewrite in_itv/=; apply/andP; split.
      by rewrite ler_ltB// e42//.
    rewrite ltrD2l.
    apply: (lt_trans _ (e42 _ e0)).
    by rewrite gtrN ?e40.
  move/(_ sub_itv).
  rewrite in_itv/=.
  apply/negP.
  rewrite negb_and; apply/orP; left.
  rewrite -ltNge.
  by rewrite gtrBl e40.
by rewrite propeqE; split.
Qed.

Lemma open_itvNyb {R : realType} (b1 : bool) (y : R) :
  open [set` (Interval -oo%O (BSide b1 y))] = b1.
Proof.
have e20 (e : R) (e0 : 0 < e) : 0 < e / 2 by rewrite divr_gt0.
have e2e (e : R) (e0 : 0 < e) : e / 2 < e.
  by rewrite {2}(splitr e) ltrDr (e20 _ e0).
have e40 (e : R) (e0 : 0 < e) : 0 < e / 2^+2 by rewrite divr_gt0.
have e42 (e : R) (e0 : 0 < e) : e / 2 ^+ 2 < e / 2.
  rewrite expr2 invfM mulrA.
  rewrite gtr_pMr//; first exact: e20.
  rewrite invf_lt1//.
  by rewrite (_ : 1 = 1%:R)// ltr_nat.
  case: b1 => //=.
- by rewrite propeqE; split.
rewrite propeqE; split => //.
rewrite falseE.
move/open_itvoo_subset.
move/(_ y).
rewrite /= in_itv/= lexx/= => /(_ isT).
move=> [e /= e0].
move/(_ (e / 2)) => /=.
rewrite sub0r normrN gtr0_norm ?e20// e2e// => /(_ isT isT).
move/(_ (y + e / (2^+2))) => /=.
have sub_itv : y + e / 2 ^+ 2 \in `]y - e / 2, y + e / 2[.
  rewrite in_itv/=; apply/andP; split.
    rewrite ler_ltD//.
    apply: (lt_trans _ (e40 _ e0)).
    by rewrite ltrNl oppr0 e20.
  by rewrite ltrD2l e42.
move/(_ sub_itv).
rewrite in_itv/=.
apply/negP.
rewrite -ltNge.
by rewrite ltrDl e40.
Qed.

Lemma not_bounded_itvby {R : realType} (b0 : bool) (r : R) :
   ~ bounded_set [set` (Interval (BSide b0 r) +oo%O)].
Proof.
suff hubr : ~ has_ubound [set z | r < z].
case: b0; rewrite set_itvE Rbounded_setE; apply/not_andP; right => //.
  apply/forallNP => x.
  have/forallNP/(_ x) := hubr.
  move/existsNP => [z/= /not_implyP[rz /negP]]; rewrite -ltNge => xz.
  apply/existsNP; exists z.
  by apply/not_implyP; split; [|apply/negP]; rewrite /= -?ltNge ?ltW.
apply/forallNP => x.
move/(_ (`|r| + 1 + (`|x| + 1))) => /=.
have rrx : r < `|r| + 1 + (`|x| + 1).
  rewrite -{1}(addr0 r).
  apply: ltrD => //.
  by rewrite (@le_lt_trans _ _ `|r|) ?ltrDl ?ler_norm.
move/(_ rrx).
apply/negP.
rewrite -ltNge -{1}(add0r x).
rewrite ltrD => //.
by rewrite (@le_lt_trans _ _ `|x|) ?ltrDl ?ler_norm.
Qed.

Lemma not_bounded_itvNyb {R : realType} (b0 : bool) (r : R) :
   ~ bounded_set [set` (Interval -oo%O (BSide b0 r))].
Proof.
suff hubr : ~ has_lbound [set z | z < r].
case: b0; rewrite set_itvE Rbounded_setE; apply/not_andP; left => //.
  apply/forallNP => x.
  have/forallNP/(_ x) := hubr.
  move/existsNP => [z/= /not_implyP[rz /negP]]; rewrite -ltNge => xz.
  apply/existsNP; exists z.
  by apply/not_implyP; split; [|apply/negP]; rewrite /= -?ltNge ?ltW.
apply/forallNP => x.
move/(_ (- (`|r| + 1 + (`|x| + 1)))) => /=.
have rxr : - (`|r| + 1 + (`|x| + 1)) < r.
  rewrite -{2}(addr0 r) opprD.
  apply: ltrD => //.
  rewrite (@lt_le_trans _ _ (- `|r|))//.
    by rewrite ltrN2 ltrDl.
  by rewrite lerNl -normrN ler_norm.
move/(_ rxr).
apply/negP.
rewrite -ltNge -{2}(add0r x).
rewrite opprD ltrD => //.
rewrite (@lt_le_trans _ _ (- `|x|))//.
  by rewrite ltrN2 ltrDl.
by rewrite lerNl -normrN ler_norm.
Qed.

Lemma not_bounded_setT {R : realType} : ~ (bounded_set [set: R]).
Proof.
apply/forallNP => x.
rewrite -implypN => _.
move/(_ (`|x| + 1)).
have xx1 : x < `|x| + 1.
  apply: (le_lt_trans (ler_norm _)).
  by rewrite ltrDl.
move/(_ xx1).
apply/existsNP => /=.
exists (`|x| + 1 + 1).
apply/not_implyP; split => //.
apply/negP; rewrite -ltNge.
rewrite [ltRHS]ger0_norm//.
by rewrite ltrDl.
Qed.

Lemma nonempty_open_bounded_itvoo {R : realType} (i : interval R) :
  [set` i] !=set0 -> open [set` i] -> bounded_set [set` i] ->
  exists a b : R, a < b /\ i = `]a, b[.
Proof.
case: i.
move=> [[l|l]|[]][[r|r]|[]];
  rewrite ?open_itvbb ?open_itvby ?open_itvNyb//=; last 10 first.
- move/[swap] => rl.
  by move/set0P; rewrite set_itv_ge ?eqxx// bnd_simp -leNgt.
- by rewrite set_itvE; move/set0P; rewrite eqxx.
- by move=> _ _ /not_bounded_itvby.
- by move=> _ _ /not_bounded_itvNyb.
- by rewrite set_itvE => /set0P/negP.
- by rewrite set_itvE => _ _ /not_bounded_setT.
- by rewrite set_itvE => /set0P/negP.
- by rewrite set_itvE => /set0P/negP.
- by rewrite set_itvE => /set0P/negP.
- by rewrite set_itvE => /set0P/negP.
- move/[swap] => rl; rewrite set_itv_ge; first by rewrite bnd_simp -leNgt.
  by move/set0P/negP.
- move/[swap] => rl; rewrite set_itv_ge; first by rewrite bnd_simp -ltNge.
  by move/set0P/negP.
- by rewrite set_itvE => /set0P/negP.
move=> [x/=]; rewrite in_itv/= => /andP[lx] /(lt_trans lx) {x lx} lr.
by exists l, r; split.
Qed.

Lemma open_nonempty_not_subset1 {R : realType} (i : interval R) :
  open [set` i] -> [set` i] !=set0 ->
  ~ (is_subset1 [set` i]).
Proof.
move=> oi [x ix].
have [e/= e0 He] := open_itvcc_subset oi ix.
have e2e : `|0 - e / 2| < e.
  rewrite sub0r normrN ger0_norm; first by rewrite mulr_ge0// ltW.
  rewrite {2}(splitr e) ltrDl.
  by rewrite mulr_gt0.
move/(_ (x - e / 2) (x + e / 2)).
apply/not_implyP; split.
  apply: (He (e / 2)) => //=.
    by rewrite mulr_gt0.
  by rewrite boundl_in_itv/= bnd_simp lerD2l ge0_cp// mulr_ge0// ltW.
apply/not_implyP; split.
  apply: (He (e / 2)) => //=.
    by rewrite mulr_gt0.
  by rewrite boundr_in_itv/= bnd_simp lerD2l ge0_cp// mulr_ge0// ltW.
apply/eqP; rewrite eq_le negb_and; apply/orP; right; rewrite -ltNge.
by rewrite ltrD2l gt0_cp// mulr_gt0.
Qed.

Lemma not_limit_point_set1 {R : realType} (A : set R) (a : R) :
  ~ limit_point A a ->
  exists e : {posnum R}, ball a e%:num `&` A `<=` [set a].
Proof.
move=> Ua; apply/not_existsP => aAa.
apply: Ua; rewrite /limit_point => /= V [e /= e0 aeV].
have /nonsubset[/= x [[aex Ax] /eqP xa]] := aAa (PosNum e0).
by exists x; split => //; exact: aeV.
Qed.

Lemma interval_ooS_old {R : realType} (A : interval R) : (A.1 <= A.2)%E ->
  `](fine A.1), (fine A.2)[ `<=` [set` A].
Proof.
move: A => [r s].
move: r => [[|]r|[|]]; move: s => [[|]s|[|]]//= rs x/=; rewrite ?in_itv//=.
- by move=> /andP[/ltW -> ->].
- by move=> /andP[/ltW -> /ltW ->].
- by move=> /andP[/ltW ->].
- by move=> /andP[-> /ltW ->].
- by move=> /andP[->].
- by move=> /andP[_ ->].
- by move=> /andP[_ /ltW ->].
- by move=> /andP[] /lt_trans /[apply]; rewrite ltxx.
- by move=> /andP[] /lt_trans /[apply]; rewrite ltxx.
Qed.

Section interior_lemmas.
Context {R : realType}.

Lemma isolated_interior_set0 (A : set R) :
  isolated (interior A) = set0.
Proof.
apply/eqP.
apply: contrapT.
move/negP.
move/set0P.
move=> [/= x [Ax /=[V]]].
rewrite nbhsE/=.
move=> [U [oU Ux] UV] => VAx.
have {V UV VAx}UAx : U `&` (interior A) = [set x].
  rewrite eqEsubset; split.
    rewrite -VAx.
    exact: setSI.
  rewrite sub1set inE; split => //.
  by rewrite inE in Ax.
have : open (U `&` (interior A)).
  apply: openI => //.
  exact: open_interior.
rewrite UAx.
move/(interior_id _).1.
rewrite interior_set1.
by rewrite eqEsubset => -[_ /(_ x erefl)].
Qed.

Lemma limit_point_interior (A : set R) :
  interior A `<=` limit_point (interior A).
Proof.
move=> /= x [e /=e0].
rewrite open_subsetE; first exact: pseudo_ball_open.
move=> ballxA.
apply/limit_pointP.
exists (fun n => x - e / n.+2%:R); split.
- move=> _/= [n _ <-].
  apply: ballxA; rewrite /ball_/=.
  rewrite opprB addrCA subrr addr0 ger0_norm.
    by rewrite divr_ge0// ltW.
  rewrite ltr_pdivrMr//.
  rewrite ltr_pMr//.
  by rewrite {1}(_ : 1 = 1%:R)// ltr_nat.
- move=> n.
  rewrite neq_lt; apply/orP; left.
  rewrite gtrBl.
  by rewrite divr_gt0.
- rewrite -{2}(subr0 x).
  apply: cvgB.
    exact: cvg_cst.
  rewrite -(mulr0 e).
  apply: cvgM.
    exact: cvg_cst.
  apply/cvgrVy.
    by apply: nearW.
  under eq_cvg do rewrite /unstable.inv_fun/= invrK.
  apply/cvgrnyP.
  rewrite cvg_shiftS.
  rewrite (cvg_shiftS (fun x => x)).
  exact: cvg_id.
Qed.

End interior_lemmas.

Section limit_point_redundant.

Lemma limit_point_open {R : realType} (U : set R) (p : R) :
  limit_point U p <-> forall V, open_nbhs p V ->
                         exists y : R, [/\ y != p, U y & V y].
Proof.
split.
  move=> Up /= V pV.
  apply: Up.
  by apply: open_nbhs_nbhs.
move=> /= H V.
rewrite nbhsE/= => -[A Ap AV].
have := H A; rewrite open_nbhs_mem => /(_ Ap)[y [yp Uy Ay]].
exists y; split => //.
exact: AV.
Qed.

(* https://math.stackexchange.com/questions/1925764/limit-point-of-the-set-of-limit-points-is-in-the-set-of-limit-points *)
Lemma limit_point_redundant {R : realType} (Z : set R) L :
  L = limit_point Z -> limit_point L `<=` L.
(* there is another proof using the fact that limit_point is closed *)
Proof.
move=> LE.
move=> /= p limlimZp.
rewrite LE.
apply/limit_point_open => U pU.
simpl in *.
have [y yp ULy] : exists2 y, y != p & (U `&` L) y.
  have [y [yp Ly Uy]] := limlimZp _ (open_nbhs_nbhs pU).
  by exists y => //.
have [V yV Vp] : exists2 V, nbhs y V & ~ V p.
  have : hausdorff_space R by [].
  rewrite ball_hausdorff => /(_ _ _ yp) -[[r1 r2]/=] => /eqP yr1pr2.
  exists (ball y r1%:num).
    exact: nbhsx_ballx.
  move=> yr1p.
  move: yr1pr2.
  rewrite -subset0.
  move/(_ p).
  by apply; split => //.
have UVy : (U `&` V) y.
  split.
    by case: ULy.
  by apply: nbhs_singleton.
have [z UVZz] : exists z, ((U `&` V) `&` Z) z.
  have : L y by case: ULy.
  rewrite LE.
  rewrite /limit_point/=.
  have : nbhs y (U `&` V).
    apply: filterI => //.
    apply: open_nbhs_nbhs.
    rewrite open_nbhs_mem; split.
      by case: pU.
    by case: UVy.
  move=> /[swap] /[apply] -[z [zy Zz UVz]].
  by exists z; split => //.
have zp : z != p.
  have zV : V z by case: UVZz => -[].
  by apply/eqP => ?; subst z.
exists z; split => //.
  by case: UVZz.
by case: UVZz => -[].
Qed.

End limit_point_redundant.

Section convex.

Lemma Monem {R : realType} (x : R) (t : {i01 R}) : (t%:num).~ *: x = x - t%:num *: x.
Proof. by rewrite /onem [LHS]mulrBl mul1r. Qed.

Lemma convex_interval {R : realType} (i : interval R) : convex_set [set` i].
Proof.
move=> /= x y t /[!inE] ix iy.
wlog : t x y ix iy / x <= y.
  move=> wlg.
  have /orP[xy|yx] := le_total x y; first exact: wlg.
  by rewrite convC/=; exact: wlg.
move=> xy.
apply: (@interval_is_interval _ _ _ _ ix iy).
rewrite /conv/=; apply/andP; split.
  rewrite -subr_ge0 addrAC -(opprB x) -Monem addrC.
  by rewrite -[leRHS]mulrBr mulr_ge0 ?subr_ge0.
rewrite -subr_ge0 opprD addrCA Monem opprB subrKC addrC.
by rewrite -[leRHS]mulrBr mulr_ge0 ?subr_ge0.
Qed.

Lemma closure_seq {R : realType} (A : set R) x : x \in closure A <->
  exists x_ : R^nat, [/\ range x_ `<=` A,
                         forall n, `|x_ n - x| < n.+1%:R^-1 &
                         x_ @ \oo --> x].
Proof.
split.
  rewrite inE => Ax.
  have : forall n, exists un : R, A un /\ `|un - x| < n.+1%:R^-1.
     move=> n.
     move: Ax => /(_ (ball x n.+1%:R^-1) (nbhsx_ballx _ _ _)).
     rewrite invr_gt0 ltr0n => /(_ isT)[un [Aun xn]].
     exists un; split => //.
     by move: xn; rewrite /ball/= distrC.
  move=> /choice[x_ Ax_]; exists x_; split.
  - by move=> r [m _ <-]; apply Ax_.
  - by move=> m; apply Ax_.
  - apply/cvgrPdist_le => /= e e0; near=> n.
    rewrite distrC (le_trans (ltW (Ax_ _).2))// invf_ple ?posrE// -natr1 -lerBlDr.
    by near: n; exact: nbhs_infty_ger.
move=> [x_ [x_A x_x x_oo]].
rewrite inE closureE => B [cloB AB].
move: x_oo.
apply: closed_cvg => //.
apply/nearW => m.
exact/AB/x_A/imageT.
Unshelve. all: end_near. Qed.

Lemma closure_convex_set {R : realType} (A : set R) : convex_set A -> convex_set (closure A).
Proof.
move=> convA x y t xA yA; apply/closure_seq.
have [x_ [x_A x_x x_oo]]:= (closure_seq _ _).1 xA.
have [y_ [y_A y_y y_oo]]:= (closure_seq _ _).1 yA.
pose z_ n := conv t (x_ n : R^o) (y_ n).
exists z_; split.
- move=> r [n _ <-].
  apply/set_mem.
  rewrite convA//; apply/mem_set.
    by apply: x_A; exact/imageT.
  by apply: y_A; exact/imageT.
- move=> n.
  rewrite /z_ convRE /conv/= opprD addrACA -!mulrBr.
  rewrite (le_lt_trans (ler_normD _ _))// !normrM.
  have [->|t0] := eqVneq t%:num 0.
    by rewrite normr0 mul0r add0r onem0 normr1 mul1r.
  have [->|t1] := eqVneq t%:num 1.
    by rewrite onem1 normr0 mul0r addr0 normr1 mul1r.
  rewrite ger0_norm// (@ger0_norm _ _.~) ?onem_ge0//.
  rewrite -[ltRHS]mul1r -[X in _ < X * _](add_onemK t%:num) [in ltRHS]mulrDl.
  rewrite ltrD//.
    by rewrite ltr_pM2l// lt_neqAle eq_sym t0/=.
  by rewrite ltr_pM2l// onem_gt0// lt_neqAle t1/=.
- by apply: cvgD; exact: cvgMl.
Qed.

Lemma convex_is_inverval {R : realType} (A : set R) : convex_set A -> is_interval A.
Proof.
move=> convA x y Ax Ay z.
have [<-|xy] := eqVneq x y.
  by rewrite -eq_le => /eqP <-.
move=> /andP[xz zy].
have := convA x y.
pose t := (y - z) / (y - x).
have t_ge0 : 0 <= t.
  rewrite divr_ge0 ?subr_ge0//.
  by rewrite (le_trans xz).
have t_le1 : t <= 1.
  rewrite ler_pdivrMr//.
    by rewrite subr_gt0 lt_neqAle xy/= (le_trans xz).
  by rewrite mul1r lerB.
have -> : z = t *: x + t.~ *: y.
  rewrite /t.
  rewrite /onem.
  rewrite -(@divff _ (y - x)) ?subr_eq0 1?eq_sym//.
  rewrite -mulrBl.
  rewrite opprB.
  rewrite (addrC (y - x)) addrA subrK.
  rewrite -[X in _ = _ + X]mulrA mulrCA.
  rewrite -[X in _ = X + _]mulrA [X in _ = X + _]mulrCA.
  rewrite -mulrDr.
  rewrite 2!mulrBl addrACA (addrC (y * x + _)).
  rewrite addrA (mulrC y x) subrK (addrC _ (z * y)) -mulrBr mulrCA mulVf ?mulr1//.
  by rewrite subr_eq0 eq_sym.
pose T := Itv01 t_ge0 t_le1.
by move/(_ T (mem_set Ax) (mem_set Ay)) /set_mem.
Qed.

Lemma smallest_convex_set {R : realType} (A B : set R) : A `<=` B ->
  convex_set B -> [set` Rhull A] `<=` B.
Proof.
move=> AB convB.
rewrite Rhull_smallest => C.
apply; split => //.
exact: convex_is_inverval.
Qed.

End convex.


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

Lemma Rhull_fst_snd {R : realType} (A : set R) : ((Rhull A).1 <= (Rhull A).2)%E.
Proof.
rewrite /Rhull; case: ifPn => /asboolP lA; case: ifPn => // /asboolP uA /=.
- by rewrite lee_fin has_bound_inf_sup//; exact/set0P.
- by rewrite leey.
- by rewrite leNye.
Qed.

Section closed_Rhull.

Lemma closed_Rhull {R : realType} (A : set R) : closed A -> closed [set` Rhull A].
Proof.
move=> cloA.
have [->|/set0P A0] := eqVneq A set0.
  by rewrite Rhull0 set_itv_ge ?bnd_simp//=; exact: closed0.
set b := sup A.
have H : has_ubound A -> A b.
  move=> ubA.
  have : forall n, exists un, A un /\ b - n.+1%:R^-1 < un <= b.
    move=> n.
    have : b - n.+1%:R^-1 < b by rewrite gtrDl.
    move=> /(sup_gt A0)[un Aun una]; exists un; split => //.
    by rewrite una/= ub_le_sup.
  move=> /choice[un Aun].
  have : un @ \oo --> b.
    apply/cvgrPdist_le => /= e e0.
    near=> n.
    have [_ /andP[bun unb]] := Aun n.
    rewrite ler_distlC; apply/andP; split.
      rewrite (le_trans _ (ltW bun))// lerB// invf_ple ?posrE// -nat1r -lerBlDl.
      by near: n; exact: nbhs_infty_ger.
    by rewrite (le_trans unb)// lerDl ltW.
  apply: closed_cvg => //; apply/nearW => n.
  by have := (Aun n).1.
rewrite /Rhull.
have [lbA|lbA] := asboolP (has_lbound A).
  set a := inf A.
  have aA : A a.
    have : forall n, exists un, A un /\ a <= un < a + n.+1%:R^-1.
      move=> n.
      have : a < a + n.+1%:R^-1 by rewrite ltrDl.
      move=> /(inf_lt A0)[un Aun una]; exists un; split => //.
      by rewrite una andbT ge_inf.
    move=> /choice[un Aun].
    have : un @ \oo --> a.
      apply/cvgrPdist_le => /= e e0.
      near=> n.
      have [_ /andP[aun una]] := Aun n.
      rewrite ler_distlC; apply/andP; split.
        by rewrite lerBlDr (le_trans aun)// lerDl ltW.
      rewrite (le_trans (ltW una))// lerD2l invf_ple ?posrE// -nat1r -lerBlDl.
      by near: n; exact: nbhs_infty_ger.
    apply: closed_cvg => //; apply/nearW => n.
    by have := (Aun n).1.
  have [ubA|ubA] := asboolP (has_ubound A).
    have Ab := H ubA.
    by rewrite !asboolT//=; exact: itv_closed_ends_closed.
  by case: asboolP => // _; exact: itv_closed_ends_closed.
have [ubA|ubA] := asboolP (has_ubound A); last exact: itv_closed_ends_closed.
by have bA : A b := H ubA; rewrite !asboolT.
Unshelve. all: end_near. Qed.

Lemma closure_Rhull {R : realType} (A : set R) :
  closure [set` Rhull A] = [set` Rhull (closure A)].
Proof.
apply/seteqP; split.
  have AA : [set` Rhull A] `<=` [set` Rhull (closure A)].
    by apply: le_Rhull; exact: subset_closure.
  have closedA : closed [set` Rhull (closure A)].
    by apply: closed_Rhull; exact: closed_closure.
  rewrite closureE => /= r.
  by move/(_ [set` Rhull (closure A)]); apply.
set C := [set` Rhull A].
have convC : convex_set C by exact: convex_interval.
have convclosureC : convex_set (closure C).
  exact: closure_convex_set.
have AcloC : A `<=` closure C.
  apply: subset_trans; last exact: subset_closure.
  exact: sub_Rhull.
have cloAcloC : closure A `<=` closure C.
  rewrite closureE.
  apply: smallest_sub => //.
  exact: closed_closure.
exact: smallest_convex_set.
Qed.

End closed_Rhull.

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

Lemma near_at_right_in_itv {R : realFieldType} [a b : R] :
  {in `[a, b[, forall y, \forall x \near y^'+, x \in `]a, b[}.
Proof.
move=> x; rewrite in_itv/= => /andP[ax xb].
near=> y; rewrite in_itv/=; apply/andP; split => //.
by rewrite (le_lt_trans ax).
Unshelve. all: by end_near. Qed.

Lemma discontinuityP1 {R : realType} (f : R -> R) (r : R) :
  discontinuity f r -> ~ {for r, continuous f}.
Proof.
rewrite /discontinuity => -[fl fr lr].
move=> /left_right_continuousP [fl' fr'].
have flr : f r = lim (f x @[x --> r^'-]) by exact/esym/cvg_lim.
have frr : f r = lim (f x @[x --> r^'+]) by exact/esym/cvg_lim.
move/cvg_ex : fl => [a fa].
have H1 : f r = a by exact: (cvg_unique _ fl' fa).
move/cvg_ex : fr => [b fb].
have H2 : f r = b by exact: (cvg_unique _ fr' fb).
by move: lr; rewrite -flr -frr eqxx.
Qed.

Lemma wlength_idfun_le {R : realType} : forall A, R.-ocitv.-measurable A ->
  ((@wlength R idfun) A <= ((wlength idfun)^*)%mu A)%E.
Proof.
move=> A mA; apply: le_ereal_inf => /= _ [F [mF AF] <-].
by apply: (wlength_sigma_subadditive idfun mF mA AF).
Qed.

Lemma measure_is_completeP {d} {T : measurableType d} {R : realType}
  (mu : {measure set T -> \bar R}) :
  measure_is_complete mu <->
  (forall B, measurable B -> mu B = 0 -> forall A, A `<=` B -> measurable A).
Proof.
split.
- by move=> cmu B mB B0 A AB; apply: cmu; exists B.
- by move=> Hmu A [B [mB B0 AB]]; exact: Hmu AB.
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

Section lebesgue_measurable.
Import MeasurableR.
Context {R : realType}.

(* {outer_measure set ocitv_type R -> \bar R} ? *)
(* and not be parsed to (set R -> \bar R) *)
(* when mue : {outer_measure set (ocitv_type R) -> \bar R},
 * mue cannot be rewrited by outer_measureT.  *)
(* caused by instance of measure_extension? *)
Fail Let mue := (@lebesgue_measure R) : {outer_measure set R -> \bar R}.
Let mue := (wlength (@idfun R))^*%mu : set R -> \bar R.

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
- rewrite [X in (X _ <= _)%E](_ : _ = lebesgue_measure)//.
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
  exists H : set R,
  [/\ Gdelta H, E `<=` H,
  mue E = mue H & lebesgue_measurability H].
Proof.
have [Eoo|] := eqVneq (mue E) +oo%E.
  exists setT; split => //.
    apply: open_Gdelta.
    exact: openT.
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
  - rewrite (@cvg_shiftS _ (\bar R) (fun n => (2 ^- n)%:E)).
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
