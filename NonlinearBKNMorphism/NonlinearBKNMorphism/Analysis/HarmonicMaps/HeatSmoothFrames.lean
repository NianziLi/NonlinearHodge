import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatRiemannianCharts
import NonlinearBKNMorphism.Analysis.HarmonicMaps.VanishingTensionLimitRegularity

/-!
Smooth chart frames for the local compactness and regularity theorems.
Fix a single reference basis and orthonormalize it on the entire open
coordinate domain. The metric varies, but the order of the basis vectors
and every algebraic operation used in its normalization are fixed.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open CompactRealFormMetricDescent

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set E}

section
variable {ι : Type*} [DecidableEq ι]

/-- The coordinate restriction keeps the next starting vector outside
the subspace already orthonormalized. -/
private structure PartialSystem (U : Set E) (g : E → Bil E) (B : Module.Basis ι ℝ E)
    (s : Finset ι) (e : E → ι → E) : Prop where
  smooth : ∀ x ∈ U, ∀ i ∈ s, ContDiffAt ℝ ∞ (fun y => e y i) x
  support : ∀ x ∈ U, ∀ j ∈ s, ∀ i ∉ s, B.coord i (e x j) = 0
  pair : ∀ x ∈ U, ∀ i ∈ s, ∀ j ∈ s,
    g x (e x i) (e x j) = if i = j then 1 else 0

private lemma project_orthogonal {g : E → Bil E} {B : Module.Basis ι ℝ E}
    {s : Finset ι} {e : E → ι → E} (he : PartialSystem U g B s e)
    {x : E} (hx : x ∈ U) (u : E) (k : ι) (hk : k ∈ s) :
    g x (e x k) (u - ∑ j ∈ s, g x (e x j) u • e x j) = 0 := by
  rw [map_sub,map_sum]
  simp only [map_smul,smul_eq_mul]
  have hid : (∑ j ∈ s, g x (e x j) u * g x (e x k) (e x j)) =
      ∑ j ∈ s, if k = j then g x (e x j) u else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [he.pair x hx k hk j hj]
    by_cases h : k = j <;> simp [h]
  rw [hid,Finset.sum_ite_eq _ _ _,ite_eq_left hk,sub_self]

private lemma basis_coord_outside {g : E → Bil E} {B : Module.Basis ι ℝ E}
    {s : Finset ι} {e : E → ι → E} (he : PartialSystem U g B s e)
    {x : E} (hx : x ∈ U) (u : E) (k : ι) (hk : k ∉ s) :
    B.coord k (u - ∑ j ∈ s, g x (e x j) u • e x j) = B.coord k u := by
  rw [map_sub,map_sum,sub_eq_self]
  apply Finset.sum_eq_zero
  intro j hj
  rw [map_smul,he.support x hx j hj k hk,smul_zero]

private theorem gram_process (g : E → Bil E)
    (hd : ∀ x ∈ U, ContDiffAt ℝ ∞ g x)
    (hs : ∀ x ∈ U, ∀ u v, g x u v = g x v u)
    (hp : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < g x v v)
    (B : Module.Basis ι ℝ E) (s : Finset ι) :
    ∃ e : E → ι → E, PartialSystem U g B s e := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0,?_,?_,?_⟩ <;> simp
  | @insert i s hi ih =>
    obtain ⟨e,he⟩ := ih
    let r (x : E) := B i - ∑ j ∈ s, g x (e x j) (B i) • e x j
    let q (x : E) := g x (r x) (r x)
    let a (x : E) := (Real.sqrt (q x))⁻¹
    let v (x : E) := a x • r x
    have hq (x : E) (hx : x ∈ U) : 0 < q x := by
      apply hp x hx
      intro h
      have hh : B.coord i (r x) = B.coord i (B i) :=
        basis_coord_outside he hx _ i hi
      rw [h,map_zero,Module.Basis.coord_apply,B.repr_self,Finsupp.single_eq_same] at hh
      exact zero_ne_one hh
    have hv (x : E) (hx : x ∈ U) : ContDiffAt ℝ ∞ v x := by
      have hr : ContDiffAt ℝ ∞ r x := by
        apply contDiffAt_const.sub
        apply ContDiffAt.sum
        intro j hj
        have hj' := he.smooth x hx j hj
        exact (((hd x hx).clm_apply hj').clm_apply contDiffAt_const).smul hj'
      have hq' : ContDiffAt ℝ ∞ q x := ((hd x hx).clm_apply hr).clm_apply hr
      have ha : ContDiffAt ℝ ∞ a x :=
        (hq'.sqrt (hq x hx).ne').inv (Real.sqrt_pos.mpr (hq x hx)).ne'
      exact ha.smul hr
    have hu (x : E) (hx : x ∈ U) : g x (v x) (v x) = 1 := by
      simp only [v,map_smul,smul_apply,smul_eq_mul]
      change a x * (a x * q x) = 1
      rw [← mul_assoc,← pow_two]
      unfold a
      rw [inv_pow,Real.sq_sqrt (hq x hx).le,inv_mul_cancel₀ (hq x hx).ne']
    have ho (x : E) (hx : x ∈ U) (j : ι) (hj : j ∈ s) :
        g x (e x j) (v x) = 0 := by
      unfold v r
      rw [map_smul,project_orthogonal he hx _ j hj,smul_zero]
    let f := fun (x : E) (j : ι) => if j = i then v x else e x j
    have hf (x : E) : f x i = v x := ite_eq_left rfl
    have hold (x : E) (j : ι) (hj : j ∈ s) : f x j = e x j :=
      ite_eq_right (show j ≠ i from fun h => hi (h ▸ hj))
    refine ⟨f,?_,?_,?_⟩
    · intro x hx j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [hf] using hv x hx
      · simpa only [fun y => hold y j hj] using he.smooth x hx j hj
    · intro x hx j hj k hk
      have hk' : k ≠ i ∧ k ∉ s := not_or.mp (fun h => hk (Finset.mem_insert.mpr h))
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hf]
        unfold v r
        rw [map_smul,basis_coord_outside he hx _ k hk'.2,Module.Basis.coord_apply,
          B.repr_self,Finsupp.single_apply,ite_eq_right (Ne.symm hk'.1),smul_zero]
      · rw [hold _ _ hj]
        exact he.support x hx j hj k hk'.2
    · intro x hx j hj k hk
      rcases Finset.mem_insert.mp hj with hj' | hj' <;>
        rcases Finset.mem_insert.mp hk with hk' | hk'
      · rw [hj',hk',hf,hu x hx,ite_eq_left rfl]
      · have hne : i ≠ k := fun h => hi (h.symm ▸ hk')
        rw [hj',hf,hold _ _ hk',hs x hx,ho x hx k hk',ite_eq_right hne]
      · have hne : j ≠ i := fun h => hi (h ▸ hj')
        rw [hk',hold _ _ hj',hf,ho x hx j hj',ite_eq_right hne]
      · rw [hold _ _ hj',hold _ _ hk',he.pair x hx j hj' k hk']

end

variable [FiniteDimensional ℝ E]

/-- The coordinate map is onto by orthogonality, hence injective by
dimension. This proof covers the empty frame in dimension zero. -/
private lemma full_expansion {m : ℕ} (hm : Module.finrank ℝ E = m)
    {e : Fin m → E} {c : Fin m → E →L[ℝ] ℝ}
    (h : ∀ i j, c i (e j) = if i = j then 1 else 0) (v : E) :
    (∑ i, c i v • e i) = v := by
  let L : E →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi (fun i => (c i).toLinearMap)
  have right (a : Fin m → ℝ) : L (∑ i, a i • e i) = a := by
    funext j
    change c j (∑ i, a i • e i) = a j
    simp only [map_sum,map_smul,smul_eq_mul,h,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have hs : Function.Surjective L := fun a => ⟨_,right a⟩
  have he : Module.finrank ℝ E = Module.finrank ℝ (Fin m → ℝ) := by
    rw [hm,Module.finrank_pi,Fintype.card_fin]
  exact ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs) (right (L v))

private lemma metric_inverse_of_positive {G : Bil E}
    (hp : ∀ v, v ≠ 0 → 0 < G v v) : G.IsInvertible := by
  apply metricMap_isInvertible
  intro u v huv
  by_contra h
  have hpos := hp _ (sub_ne_zero.mpr h)
  rw [map_sub G u v,huv,sub_self,zero_apply] at hpos
  exact (lt_irrefl 0) hpos

omit [FiniteDimensional ℝ E] in
private lemma metric_jet {g : E → Bil E} {x : E} (h : ContDiffAt ℝ ∞ g x)
    (u v w : E) : fderiv ℝ (fun y => g y v w) x u = fderiv ℝ g x u v w := by
  have hd := (((h.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x (𝕜 := ℝ))).clm_apply (hasFDerivAt_const w x (𝕜 := ℝ)))
  simpa using DFunLike.congr_fun hd.fderiv u

/-- A smooth positive metric has a smooth orthonormal moving frame on
its full coordinate domain, with the given metric Christoffel symbols. -/
theorem smoothFramesExist (hu : IsOpen U) (g : E → Bil E)
    (hd : ∀ x ∈ U, ContDiffAt ℝ ∞ g x)
    (hs : ∀ x ∈ U, ∀ u v, g x u v = g x v u)
    (hp : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < g x v v) :
    ∃ A : LocalCompactness.MovingFrame E (Fin (Module.finrank ℝ E)) U,
      SmoothOrthonormal A ∧ A.conn = metricChristoffel g ∧
      ∀ x ∈ U, ∀ v w, LocalCompactness.frameInner A.co x v w = g x v w := by
  obtain ⟨e,he⟩ := gram_process g hd hs hp (Module.finBasis ℝ E) Finset.univ
  let c := fun (x : E) i => g x (e x i)
  have hvec (x : E) (hx : x ∈ U) (i) : ContDiffAt ℝ ∞ (fun y => e y i) x :=
    he.smooth x hx i (Finset.mem_univ i)
  have hco (x : E) (hx : x ∈ U) (i) : ContDiffAt ℝ ∞ (fun y => c y i) x :=
    (hd x hx).clm_apply (hvec x hx i)
  have hdual (x : E) (hx : x ∈ U) (i j) : c x i (e x j) = if i = j then 1 else 0 :=
    he.pair x hx i (Finset.mem_univ _) j (Finset.mem_univ _)
  have hexp (x : E) (hx : x ∈ U) (v : E) : (∑ i, c x i v • e x i) = v :=
    full_expansion rfl (hdual x hx) v
  have hmetric (x : E) (hx : x ∈ U) (v w : E) :
      LocalCompactness.frameInner c x v w = g x v w := by
    calc
      _ = g x w (∑ i, c x i v • e x i) := by
        rw [LocalCompactness.frameInner,map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_smul,smul_eq_mul,hs x hx w]
      _ = g x v w := by rw [hexp x hx v,hs x hx w v]
  have hinv (x : E) (hx : x ∈ U) : (g x).IsInvertible := metric_inverse_of_positive (hp x hx)
  have hder (x : E) (hx : x ∈ U) (u v w : E) :
      fderiv ℝ (fun y => LocalCompactness.frameInner c y v w) x u = fderiv ℝ g x u v w := by
    have hh : (fun y => LocalCompactness.frameInner c y v w) =ᶠ[𝓝 x] (fun y => g y v w) := by
      filter_upwards [hu.mem_nhds hx] with y hy
      exact hmetric y hy v w
    rw [hh.fderiv_eq,metric_jet (hd x hx)]
  let A : LocalCompactness.MovingFrame E (Fin (Module.finrank ℝ E)) U :=
    { vec := e
      co := c
      expand := hexp
      dual := hdual
      vecDiff := fun x hx i => (hvec x hx i).of_le (by simp)
      coDiff := fun x hx i => (hco x hx i).of_le (by simp)
      conn := metricChristoffel g
      connCont := fun x hx => (contDiffAt_metricChristoffel (hd x hx) (hinv x hx)).continuousAt
      koszul := by
        intro x hx u v w
        rw [hmetric x hx, isMetricChristoffelAt_metricChristoffel (hinv x hx) u v w,
          hder x hx u v w,hder x hx v u w,hder x hx w u v]
        ring }
  exact ⟨A,fun x hx i => ⟨hvec x hx i,hco x hx i⟩,rfl,hmetric⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
