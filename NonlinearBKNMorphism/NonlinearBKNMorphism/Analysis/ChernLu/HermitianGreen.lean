import NonlinearBKNMorphism.Analysis.ChernLu.LeeForm

/-!
# Hermitian Green formulas with the Lee-form term

This calculation allows a nonclosed inverse density. In the divergence
of the current dual to the derivative pairing, the derivative of the
inverse density contributes the contraction with Λdω. We retain it in
each Green formula, with separate signs for the two types.
-/

noncomputable section
open Complex Filter MeasureTheory Measure
open scoped Topology Manifold

namespace NonlinearBKNMorphism.ChernLu
open NonlinearBKNMorphism.Bochner

variable {E M T V : Type*} {n : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [MeasurableSpace M]
  {μ : Measure M} {ν : Measure E} {A : VolumeAtlas μ ν}

/-- The two functions Lx, Ly are the components of Λdω in the chosen
unitary frame, recorded as a real covector. The reference basis of the
atlas may be arbitrary. -/
structure HermitianVolume (A : VolumeAtlas μ ν) (n : ℕ) where
  D : Fin A.count → Fin A.dim → Fin A.dim → E → ℝ
  W : Fin A.count → Fin A.dim → Fin A.dim → E → ℝ
  r : Fin A.count → E → ℝ
  v : Fin A.count → M → Fin n → E
  w : Fin A.count → M → Fin n → E
  Lx : M → Fin n → ℝ
  Ly : M → Fin n → ℝ
  coeff : Fin A.count → M → E →L[ℝ] ℝ
  density : ∀ i p, p ∈ (A.patch i).chart.source →
    (A.patch i).jac p * r i ((A.patch i).chart p) = 1
  localData : ∀ i y, y ∈ (A.patch i).chart.target →
    InverseFormAt A.basis (r i) (D i) (W i) y
  leeBasis : ∀ i p, p ∈ (A.patch i).chart.source → ∀ k,
    coeff i p (A.basis k) = leeCoeff A.basis (r i) (D i) (W i) ((A.patch i).chart p) k
  leeX : ∀ i p, p ∈ (A.patch i).chart.source → ∀ j, coeff i p (v i p j) = Lx p j
  leeY : ∀ i p, p ∈ (A.patch i).chart.source → ∀ j, coeff i p (w i p j) = Ly p j
  inverse : ∀ i p, p ∈ (A.patch i).chart.source → ∀ B : E →L[ℝ] E →L[ℝ] ℝ,
    (A.patch i).jac p * (∑ j, ∑ l, D i j l ((A.patch i).chart p) * B (A.basis j) (A.basis l)) =
      ∑ k, (B (v i p k) (w i p k) - B (w i p k) (v i p k))

variable {g : HermitianVolume A n}

/-- Intrinsic vector field dual to a first-order pairing in each patch. -/
structure HermitianCurrent (g : HermitianVolume A n) where
  α : Fin A.count → E → E →L[ℝ] ℝ
  vector : (p : M) → TangentSpace 𝓘(ℝ, E) p
  smooth : ∀ i y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 1 (α i) y
  regular : ∀ i j y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 1 (A.weighted vector i j) y
  dual : ∀ i j y, y ∈ (A.patch i).chart.target →
    A.weighted vector i j y = ∑ l, g.D i j l y * α i y (A.basis l)

namespace HermitianVolume

/-- Trilinear extension of the cyclic exterior-derivative coefficients
to the full real coordinate space. -/
def form3 [FiniteDimensional ℝ E] (b : Module.Basis (Fin n) ℝ E)
    (C : Fin n → Fin n → Fin n → ℝ) (Z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i, b.repr Z i •
    (∑ j, (b.coord j).toContinuousLinearMap.smulRight
      (∑ k, C i j k • (b.coord k).toContinuousLinearMap))

omit [MeasurableSpace E] in
theorem form3_basis [FiniteDimensional ℝ E] (b : Module.Basis (Fin n) ℝ E)
    (C : Fin n → Fin n → Fin n → ℝ) (i j k : Fin n) :
    form3 b C (b i) (b j) (b k) = C i j k := by
  simp [form3, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp [Finsupp.single_apply, ite_mul, mul_ite]

variable (g : HermitianVolume A n) [FiniteDimensional ℝ E]

/-- dω(Z,X,Y) from the ordinary coordinate formula for d on two-forms. -/
def exterior (i : Fin A.count) (p : M) : E → E →L[ℝ] E →L[ℝ] ℝ :=
  let d := fun j k l => fderiv ℝ (g.W i k l) ((A.patch i).chart p) (A.basis j)
  form3 A.basis (fun z j l => d j l z - d l j z + d z j l)

private theorem skew {i : Fin A.count} {p : M} (hp : p ∈ (A.patch i).chart.source)
    (z : Fin A.dim) (X Y : E) :
    g.exterior i p (A.basis z) X Y = -g.exterior i p (A.basis z) Y X := by
  have skew_basis (j l : Fin A.dim) :
      g.exterior i p (A.basis z) (A.basis j) (A.basis l) =
        -g.exterior i p (A.basis z) (A.basis l) (A.basis j) := by
    have ht := (A.patch i).chart.open_target.mem_nhds ((A.patch i).chart.map_source hp)
    have hw : g.W i j l =ᶠ[𝓝 ((A.patch i).chart p)] -(g.W i l j) :=
      eventually_of_mem ht fun y hy => (g.localData i y hy).altW _ _
    unfold exterior
    dsimp only
    rw [form3_basis, form3_basis, hw.fderiv_eq, fderiv_neg, _root_.neg_apply]
    ring
  rw [← A.basis.sum_repr X, ← A.basis.sum_repr Y]
  simp only [_root_.map_sum, _root_.map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [skew_basis l j]; ring

/-- Contraction with Λ is the trace in real orthonormal pairs. This
identifies the coefficients previously computed using the inverse
matrix with the intrinsic contraction in a unitary frame. -/
theorem lee_trace {i : Fin A.count} {p : M} (hp : p ∈ (A.patch i).chart.source)
    (Z : E) :
    g.coeff i p Z = ∑ j, g.exterior i p Z (g.v i p j) (g.w i p j) := by
  have h (z : Fin A.dim) :
      g.coeff i p (A.basis z) =
        ∑ j, g.exterior i p (A.basis z) (g.v i p j) (g.w i p j) := by
    have he := g.inverse i p hp (g.exterior i p (A.basis z))
    have hsk (j : Fin n) := g.skew hp z (g.w i p j) (g.v i p j)
    simp only [hsk, sub_neg_eq_add, ← two_mul, ← Finset.mul_sum] at he
    unfold exterior at he
    simp only [form3_basis] at he
    rw [g.leeBasis i p hp]
    unfold leeCoeff lee
    have hr := (g.localData i _ ((A.patch i).chart.map_source hp)).pos
    have hdens := g.density i p hp
    rw [div_eq_iff (by positivity)]
    calc
      _ = (A.patch i).jac p * (∑ j, ∑ l, g.D i j l ((A.patch i).chart p) *
          (fderiv ℝ (g.W i l z) ((A.patch i).chart p) (A.basis j) -
           fderiv ℝ (g.W i j z) ((A.patch i).chart p) (A.basis l) +
           fderiv ℝ (g.W i j l) ((A.patch i).chart p) (A.basis z))) *
          g.r i ((A.patch i).chart p) := by
            rw [mul_right_comm, hdens, one_mul]
      _ = _ := by rw [he]; unfold exterior; ring
  have hx : g.exterior i p Z = ∑ j, A.basis.repr Z j • g.exterior i p (A.basis j) := by
    ext X Y
    simp [exterior, form3, Module.Basis.repr_self]
    simp [Finsupp.single_apply, ite_mul]
  rw [hx]
  conv_lhs => rw [← A.basis.sum_repr Z]
  simp only [_root_.map_sum, _root_.map_smul, h, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The (1,0) coefficient of Λdω for k = −1, and its conjugate for
k = 1. The vectors v,w are the chart images of X,JX, respectively. -/
def leeType (k : ℝ) (i : Fin A.count) (p : M) (j : Fin n) : ℂ :=
  ∑ l, ((g.exterior i p (g.v i p j) (g.v i p l) (g.w i p l) : ℂ) +
      (k:ℂ) * I * (g.exterior i p (g.w i p j) (g.v i p l) (g.w i p l) : ℂ)) / 2

theorem leeType_eq (k : ℝ) {i : Fin A.count} {p : M} (hp : p ∈ (A.patch i).chart.source)
    (j : Fin n) :
    g.leeType k i p j = ((g.Lx p j : ℂ) + (k:ℂ) * I * (g.Ly p j : ℂ)) / 2 := by
  rw [← g.leeX i p hp, ← g.leeY i p hp, g.lee_trace hp, g.lee_trace hp]
  simp only [leeType, ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]

end HermitianVolume

namespace HermitianCurrent
variable (a : HermitianCurrent g)

private theorem product (i : Fin A.count) (j : Fin A.dim) (y : E)
    (hy : y ∈ (A.patch i).chart.target) :
    fderiv ℝ (A.weighted a.vector i j) y (A.basis j) =
    ∑ l, (fderiv ℝ (g.D i j l) y (A.basis j) * a.α i y (A.basis l) +
      g.D i j l y * fderiv ℝ (a.α i) y (A.basis j) (A.basis l)) := by
  have hp (l : Fin A.dim) := ((g.localData i y hy).smoothD j l).hasFDerivAt.mul
    (((a.smooth i y hy).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const (A.basis l) y))
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun l _ => hp l)
  have h : A.weighted a.vector i j =ᶠ[𝓝 y] fun z =>
      ∑ l, g.D i j l z * a.α i z (A.basis l) :=
    eventually_of_mem ((A.patch i).chart.open_target.mem_nhds hy) fun z hz => a.dual i j z hz
  rw [(hs.congr_of_eventuallyEq h).fderiv]
  simp [mul_comm, add_comm]

/-- The divergence contribution in a general Hermitian chart is the
alternating derivative plus the exterior product of the Lee form
and the one-form of the current. -/
theorem divergence (i : Fin A.count) (p : M) (hp : p ∈ (A.patch i).chart.source) :
    A.divIn a.vector i p =
    let y := (A.patch i).chart p
    (∑ j, (fderiv ℝ (a.α i) y (g.v i p j) (g.w i p j) -
      fderiv ℝ (a.α i) y (g.w i p j) (g.v i p j))) +
    ∑ j, (g.Lx p j * a.α i y (g.w i p j) - g.Ly p j * a.α i y (g.v i p j)) := by
  let y := (A.patch i).chart p
  have hy := (A.patch i).chart.map_source hp
  have h := g.inverse i p hp ((g.coeff i p).smulRight (a.α i y))
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, g.leeX i p hp,
    g.leeY i p hp] at h
  dsimp only
  rw [← h, ← g.inverse i p hp (fderiv ℝ (a.α i) y), ← mul_add]
  unfold VolumeAtlas.divIn
  congr 1
  simp_rw [a.product i _ _ hy, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j l =>
    g.D i j l ((A.patch i).chart p) * (g.coeff i p (A.basis j) * a.α i y (A.basis l)))]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_mul, (g.localData i _ hy).divergence l, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [g.leeBasis i p hp]; unfold y; ring

end HermitianCurrent

namespace Frame

variable [NormedAddCommGroup T] [NormedSpace ℂ T]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {B : M → Module.Basis (Fin n) ℂ E} {v : M → Fin n → V}
  (t : ∀ p, Frame B v p T)

/-- For k = −1 this pairs D' a with (Λdω)^{1,0} ⊗ a.
For k = 1 it pairs D'' a with the conjugate coefficient. -/
def torsionPair (g : HermitianVolume A n) (k : ℝ) (p : M) : ℝ :=
  let x := chartAt E p p
  ∑ j, (g.Lx p j * Flux.component k (t p).a ((t p).dx j (t p).a) ((t p).dy j (t p).a) x +
    g.Ly p j * Flux.component (-k) (t p).a ((t p).dy j (t p).a) ((t p).dx j (t p).a) x) / 4

/-- The sign k = −1 selects the (1,0) parts of both factors.
The two factors 1/2 come separately from these projections. -/
theorem torsionPair_complex (g : HermitianVolume A n) (k : ℝ) (hk : k ^ 2 = 1) (p : M) :
    torsionPair t g k p =
    let x := chartAt E p p
    ∑ j, (inner ℂ
      ((2:ℂ)⁻¹ • ((t p).dx j (t p).a x + (k:ℂ) • I • (t p).dy j (t p).a x))
      ((((g.Lx p j : ℂ) + (k:ℂ) * I * (g.Ly p j : ℂ)) / 2) • (t p).a x)).re := by
  unfold torsionPair
  dsimp only
  apply Finset.sum_congr rfl
  intro j _
  simp only [Flux.component, Pi.add_apply, Pi.smul_apply, Flux.pair, smul_eq_mul,
    real_inner_eq_re_inner ℂ, RCLike.re_to_complex, inner_add_left, inner_smul_left,
    inner_smul_right, map_inv₀, map_ofNat, conj_ofReal, conj_I, mul_re, mul_im, add_re, add_im,
    neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im, div_ofNat_re, div_ofNat_im]
  ring_nf
  simp [hk]
  ring

def IsHermitianCurrent (k : ℝ) (a : HermitianCurrent g) : Prop :=
  ∀ i p, p ∈ (A.patch i).chart.source →
    CurrentAt t k (A.patch i).chart p (a.α i) (g.v i p) (g.w i p)

theorem hermitian_divergence {k : ℝ} {a : HermitianCurrent g} (h : IsHermitianCurrent t k a) :
    A.HasDivergence a.vector (fun p => traceFlux t k p + torsionPair t g k p) := by
  refine ⟨a.regular, ?_⟩
  intro i p hp
  have hi := h i p hp
  rw [a.divergence i p hp, hi.trace t
    ((a.smooth i _ ((A.patch i).chart.map_source hp)).differentiableAt one_ne_zero)]
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hx := (hi.x j).self_of_nhds
  have hy := (hi.y j).self_of_nhds
  simp only [Flux.pullComponent, transition_center, hi.frameX, hi.frameY, Pi.smul_apply,
    smul_eq_mul] at hx hy
  rw [hx, hy]
  ring

variable [BorelSpace E] [FiniteDimensional ℝ E] [IsAddHaarMeasure ν]

theorem green_of_hermitian (hm : MetricFrames t)
    {a b : HermitianCurrent g} (ha : IsHermitianCurrent t (-1) a)
    (hb : IsHermitianCurrent t 1 b)
    (hprime : Integrable (fun p => (t p).primeNorm) μ)
    (hbar : Integrable (fun p => (t p).barNorm) μ)
    (ht : Integrable (torsionPair t g (-1)) μ)
    (htb : Integrable (torsionPair t g 1) μ) :
    Green μ t (torsionPair t g (-1)) (torsionPair t g 1) := by
  have hp := (hermitian_divergence t ha).stokes
  have hq := (hermitian_divergence t hb).stokes
  simp only [prime_flux t hm] at hp
  simp only [bar_flux t hm] at hq
  have u := green_step (r := fun p => (t p).primeTrace) hprime ht hp
  have w := green_step (r := fun p => (t p).barTrace) hbar htb hq
  exact ⟨u.2, w.2, u.1, w.1, ht, htb⟩

/-- Proposition 3.14 with both Green identities discharged.
The left side is the squared norm of the actual pullback of dbar H.
The last integral is written with the two types of the Lee pairing. -/
theorem integrated_of_hermitian [CompactSpace M] [OpensMeasurableSpace M]
    [IsFiniteMeasureOnCompacts μ] (s : ∀ p, Frame B v p (E × V))
    (u : ∀ p, GraphGauge (s p))
    {a b : HermitianCurrent g} (ha : IsHermitianCurrent s (-1) a)
    (hb : IsHermitianCurrent s 1 b)
    (hprime : Continuous (fun p => (s p).primeNorm))
    (hbar : Continuous (fun p => (s p).barNorm))
    (ht : Continuous (torsionPair s g (-1))) (htb : Continuous (torsionPair s g 1)) :
    (∫ p, (u p).gauge.defectNorm ∂μ) = (∫ p, (s p).primeNorm ∂μ) +
      (1/2 : ℝ) * (∫ p, (s p).total ∂μ) +
      ∫ p, (torsionPair s g (-1) p - torsionPair s g 1 p) ∂μ := by
  have hm : MetricFrames s := ⟨fun p => (u p).gauge.smooth, fun p => (u p).gauge.unitaryX,
    fun p => (u p).gauge.unitaryY⟩
  have hi {f : M → ℝ} (h : Continuous f) : Integrable f μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG := green_of_hermitian s hm ha hb (hi hprime) (hi hbar) (hi ht) (hi htb)
  exact integrated μ s hG hm.smooth (fun p => (u p).gauge.defectNorm)
    (fun p => (u p).gauge.norm_eq)

end Frame
end NonlinearBKNMorphism.ChernLu

