import NonlinearBKNMorphism.Analysis.ChernLu.TorsionOperator
import Batteries.Tactic.OpenPrivate

/-!
# Reality of the integrated torsion term

The imaginary part of the torsion pairing is the divergence of the
field dual to d(|a|²/4) under the fundamental bivector. Symmetry of the
Hessian removes the ordinary trace, and the remaining Lee contribution
has zero integral by Stokes.
-/

noncomputable section

namespace NonlinearBKNMorphism.ChernLu.Frame

open Bochner Complex Filter MeasureTheory
open scoped Manifold Topology ContDiff

section Scalar

open private mvfderiv_chart from NonlinearBKNMorphism.Analysis.ChernLu.TensorCurrent

variable {E M : Type*} {n : ℕ} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (B : M → Module.Basis (Fin n) ℂ E) (f : M → ℝ)

local notation "center" => (fun p : M => chartAt E p p)

/-- Differential of f in the preferred coordinates of the tangent bundle. -/
def scalarDiff (p : M) : E →L[ℝ] ℝ :=
  fderiv ℝ (f ∘ (chartAt E p).symm) (center p)

/-- The Hamiltonian field in the unitary planes. -/
def scalarField (p : M) : TangentSpace 𝓘(ℝ,E) p :=
  show E from ∑ j, (scalarDiff f p (I • B p j) • B p j -
    scalarDiff f p (B p j) • (I • B p j))

variable [MeasurableSpace E] [MeasurableSpace M] {μ : Measure M} {ν : Measure E}
    {A : VolumeAtlas μ ν} {g : HermitianVolume A n}
    (ha : AdaptedAtlas A B g.v g.w)
    (hc : ∀ i y, y ∈ (A.patch i).chart.target →
      ContDiffAt ℝ 2 (f ∘ (A.patch i).chart.symm) y)

include ha hc in
private theorem scalar_coord (i : Fin A.count) (p : M)
    (hp : p ∈ (A.patch i).chart.source) (X : E) :
    fderiv ℝ (f ∘ (A.patch i).chart.symm) ((A.patch i).chart p)
      (fderiv ℝ (transition (A.patch i).chart p) (center p) X) = scalarDiff f p X := by
  let c := (A.patch i).chart
  let P := transition c p
  have h₁ := (ha.smooth i p hp).differentiableAt (by norm_num)
  have h₂ : DifferentiableAt ℝ (f ∘ c.symm) (P (center p)) := by
    rw [show P (center p) = c p from transition_center c p]
    exact (hc i _ (c.map_source hp)).differentiableAt (by norm_num)
  have h₃ : (f ∘ c.symm) ∘ P =ᶠ[𝓝 (center p)] f ∘ (chartAt E p).symm := by
    have h : (chartAt E p).symm (center p) ∈ c.source := by
      rwa [(chartAt E p).left_inv (mem_chart_source _ _)]
    filter_upwards [((chartAt E p).symm.continuousAt
      ((chartAt E p).map_source (mem_chart_source _ _))).preimage_mem_nhds
      (c.open_source.mem_nhds h)] with y hy
    exact congrArg f (c.left_inv hy)
  have he := (h₂.hasFDerivAt.comp _ h₁.hasFDerivAt).congr_of_eventuallyEq h₃.symm
  have h := he.fderiv
  rw [show P (center p) = c p from transition_center c p] at h
  exact (DFunLike.congr_fun h X).symm

variable [FiniteDimensional ℝ E]

include ha hc in
private theorem scalar_weighted (i : Fin A.count) (j : Fin A.dim) (y : E)
    (hy : y ∈ (A.patch i).chart.target) :
    A.weighted (scalarField B f) i j y =
      ∑ l, g.D i j l y * fderiv ℝ (f ∘ (A.patch i).chart.symm) y (A.basis l) := by
  let c := (A.patch i).chart
  let p := c.symm y
  have hp : p ∈ c.source := c.map_target hy
  let L := fderiv ℝ (f ∘ (A.patch i).chart.symm) ((A.patch i).chart p)
  have hv : fderiv ℝ (transition (A.patch i).chart p) (center p) (scalarField B f p) =
      ∑ k, (L (g.w i p k) • g.v i p k - L (g.v i p k) • g.w i p k) := by
    unfold scalarField
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sub, map_smul _ (scalarDiff f p (I • B p k)), map_smul _ (scalarDiff f p (B p k)),
      ← scalar_coord B f ha hc i p hp (I • B p k),
      ← scalar_coord B f ha hc i p hp (B p k), ha.frameX i p hp, ha.frameY i p hp]
  have hb := g.inverse i p hp ((A.basis.coord j).toContinuousLinearMap.smulRight L)
  have he : (A.patch i).chart p = y := c.right_inv hy
  rw [Finset.sum_eq_single j] at hb
  · unfold L at hv hb
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, ite_true, one_mul, he] at hb
    have hd : (A.patch i).jac p ≠ 0 := ((A.patch i).positive p hp).ne'
    unfold VolumeAtlas.weighted VolumeAtlas.coordVector
    dsimp only
    rw [div_eq_iff hd, mul_comm _ ((A.patch i).jac p), mvfderiv_chart i p hp, hv]
    rw [← Module.Basis.coord_apply]
    simp only [map_sum, map_sub, map_smul, smul_eq_mul, he]
    rw [hb]
    exact Finset.sum_congr rfl fun m _ => by simp only [Module.Basis.coord_apply]; ring
  · intro r _ hr
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, hr]
  · simp

variable (hD : ∀ i j l y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 1 (g.D i j l) y)

include ha hc hD in
private def scalarCurrent : HermitianCurrent g where
  α i := fderiv ℝ (f ∘ (A.patch i).chart.symm)
  vector := scalarField B f
  smooth i y hy := (hc i y hy).fderiv_right (by norm_num)
  dual := scalar_weighted B f ha hc
  regular i j y hy := by
    have he : A.weighted (scalarField B f) i j =ᶠ[𝓝 y] fun z =>
        ∑ l, g.D i j l z * fderiv ℝ (f ∘ (A.patch i).chart.symm) z (A.basis l) := by
      filter_upwards [(A.patch i).chart.open_target.mem_nhds hy] with z hz
      exact scalar_weighted B f ha hc i j z hz
    refine ContDiffAt.congr_of_eventuallyEq ?_ he
    apply ContDiffAt.sum
    exact fun l _ => (hD i j l y hy).mul
      (((hc i y hy).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)

/-- Contraction of the alternating product ΛdΩ ∧ df. -/
def leeGradient (g : HermitianVolume A n) (p : M) : ℝ :=
  ∑ j, (g.Lx p j * scalarDiff f p (I • B p j) - g.Ly p j * scalarDiff f p (B p j))

include ha hc hD in
/-- The Hessian of a real potential is symmetric, so its alternating
trace vanishes. Only the Lee contraction remains in the divergence. -/
theorem leeGradient_divergence :
    A.HasDivergence (scalarField B f) (leeGradient B f g) := by
  let a := scalarCurrent B f ha hc hD
  refine ⟨a.regular, ?_⟩
  intro i p hp
  have hs := (hc i _ ((A.patch i).chart.map_source hp)).isSymmSndFDerivAt (by simp)
  have ht (j : Fin n) :
      fderiv ℝ (a.α i) ((A.patch i).chart p) (g.v i p j) (g.w i p j) =
        fderiv ℝ (a.α i) ((A.patch i).chart p) (g.w i p j) (g.v i p j) := hs _ _
  symm
  change A.divIn a.vector i p = _
  rw [a.divergence i p hp]
  simp only [ht, sub_self, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [← scalar_coord B f ha hc i p hp (I • B p j),
    ← scalar_coord B f ha hc i p hp (B p j), ha.frameX i p hp, ha.frameY i p hp]
  rfl

include ha hc hD in
theorem integral_leeGradient [BorelSpace E] [ν.IsAddHaarMeasure] :
    Integrable (leeGradient B f g) μ ∧ (∫ p, leeGradient B f g p ∂μ) = 0 :=
  (leeGradient_divergence B f ha hc hD).stokes

end Scalar

section Potential

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

local instance : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W

private theorem quarter_diff {x : E} {f : E → ℝ} {a : E → W}
    (he : f =ᶠ[𝓝 x] fun z => (1/4:ℝ) * ‖a z‖ ^ 2)
    (ha : DifferentiableAt ℝ a x) {R : E → W →L[ℝ] W} (hR : UnitaryAt R x) (X : E) :
    fderiv ℝ f x X = (inner ℂ (cov R X a x) (a x)).re / 2 := by
  have h := ((ha.hasFDerivAt.norm_sq).const_mul (1/4:ℝ)).congr_of_eventuallyEq he
  have hs := hR.skew.self_of_nhds (a x) (a x)
  rw [real_inner_comm (R x (a x)) (a x)] at hs
  change _ = RCLike.re (inner ℂ (cov R X a x) (a x)) / 2
  rw [h.fderiv, cov, ← real_inner_eq_re_inner ℂ, inner_add_left]
  simp only [_root_.add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    real_inner_comm (fderiv ℝ a x X), two_smul]
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 M]

local instance : IsManifold 𝓘(ℝ,E) ∞ M := Graphs.realBaseSmooth E M

private theorem smooth_in_chart (f : M → ℝ)
    (hf : ∀ p, ContDiffAt ℝ 2 (f ∘ (chartAt E p).symm) (chartAt E p p))
    (q : M) (y : E) (hy : y ∈ (chartAt E q).target) :
    ContDiffAt ℝ 2 (f ∘ (chartAt E q).symm) y := by
  let c := chartAt E q
  let p := c.symm y
  let d := chartAt E p
  let P := d ∘ c.symm
  have hp : c.symm y ∈ d.source := mem_chart_source _ _
  have h₁ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm y :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hy)
  have h₂ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d (c.symm y) :=
    contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hp)
  have hP : ContDiffAt ℝ 2 P y := (h₂.comp _ h₁).contDiffAt.of_le (by simp)
  have hd : ContDiffAt ℝ 2 (f ∘ d.symm) (P y) := hf p
  apply (hd.comp _ hP).congr_of_eventuallyEq
  filter_upwards [h₁.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hp)] with z hz
  exact (congrArg f (d.left_inv hz)).symm

end Potential

section Torsion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem mixed_im (a b : ℝ) (x y w : V) :
    (inner ℂ ((2:ℂ)⁻¹ • (x + ((-1:ℝ):ℂ) • I • y))
      ((((a:ℂ) + ((-1:ℝ):ℂ) * I * (b:ℂ)) / 2) • w)).im -
    (inner ℂ ((2:ℂ)⁻¹ • (x + ((1:ℝ):ℂ) • I • y))
      ((((a:ℂ) + ((1:ℝ):ℂ) * I * (b:ℂ)) / 2) • w)).im =
      a * ((inner ℂ y w).re / 2) - b * ((inner ℂ x w).re / 2) := by
  simp only [inner_add_left, inner_smul_left, inner_smul_right, map_div₀, map_one, map_ofNat,
    conj_ofReal, conj_I, mul_re, mul_im, add_re, add_im, neg_re, neg_im,
    I_re, I_im, inv_eq_one_div, one_re, one_im, ofReal_re, ofReal_im, div_ofNat_re, div_ofNat_im]
  ring

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) 1 M] (Ω : Subfibrations.TwoForm E M)
    (hΩ : Subfibrations.Hermitian (baseComplex E M) Ω)
    [FiniteDimensional ℂ V] {v : M → Fin (Module.finrank ℂ E) → V}
    (s : ∀ p, Frame (unitaryFrame Ω hΩ) v p (E × V)) (u : ∀ p, GraphGauge (s p))

local notation "center" => (fun p : M => chartAt E p p)
local notation "frameΩ" => unitaryFrame Ω hΩ
local notation "potential" => (fun p : M => (1/4:ℝ) * Schwarz.energy v p)

private theorem bracket_im (k : ℝ) (hk : k ^ 2 = 1) (p : M) :
    (inner ℂ ((s p).torsionBracket k (lambdaType Ω hΩ k ∘ (chartAt E p).symm)
      (center p)) ((s p).a (center p))).im =
    ∑ j, (inner ℂ ((2:ℂ)⁻¹ • ((s p).dx j (s p).a (center p) +
      (k:ℂ) • I • (s p).dy j (s p).a (center p)))
      ((((leeForm Ω hΩ p (frameΩ p j) : ℂ) +
        (k:ℂ) * I * (leeForm Ω hΩ p (I • frameΩ p j) : ℂ)) / 2) • (s p).a (center p))).im := by
  rw [torsionBracket_eq, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, im_sum]
  simp only [Function.comp_apply, (chartAt E p).left_inv (mem_chart_source _ _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← lambdaType_eq Ω hΩ k hk]
  rfl

omit [FiniteDimensional ℂ V] in
private theorem potential_germ (p : M) :
    potential ∘ (chartAt E p).symm =ᶠ[𝓝 (center p)] fun z => (1/4:ℝ) * ‖(s p).a z‖ ^ 2 :=
  (s p).localNorm.mono fun _ hx => congrArg ((1/4:ℝ) * ·) hx

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [T2Space M] [SecondCountableTopology M]

include u in
theorem torsionOperator_im (p : M) :
    (inner ℂ (torsionOperator Ω hΩ s p) ((s p).a (center p))).im =
      leeGradient frameΩ potential (hermitianVolume Ω hΩ) p := by
  rw [torsionOperator, inner_sub_left, sub_im, bracket_im Ω hΩ s (-1) (by norm_num),
    bracket_im Ω hΩ s 1 (by norm_num), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have ha := (u p).gauge.smooth.differentiableAt (by norm_num)
  have he := potential_germ Ω hΩ s p
  rw [mixed_im, scalarDiff, quarter_diff he ha ((u p).gauge.unitaryY j) (I • frameΩ p j),
    quarter_diff he ha ((u p).gauge.unitaryX j) (frameΩ p j)]
  rfl

local instance : IsManifold 𝓘(ℝ,E) ∞ M := Graphs.realBaseSmooth E M
local instance : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E

include u in
/-- The imaginary part already has zero integral before any assumption
on overlaps of tensor components beyond the scalar norm. -/
theorem torsion_im_integral :
    Integrable (fun p => (inner ℂ (torsionOperator Ω hΩ s p) ((s p).a (center p))).im)
        (wedgeVolume Ω hΩ) ∧
    (∫ p, (inner ℂ (torsionOperator Ω hΩ s p) ((s p).a (center p))).im
      ∂wedgeVolume Ω hΩ) = 0 := by
  simp_rw [torsionOperator_im Ω hΩ s u, wedgeVolume_eq_metric hΩ]
  have hf (p : M) : ContDiffAt ℝ 2 (potential ∘ (chartAt E p).symm) (center p) :=
    (contDiffAt_const.mul (ContDiffAt.norm_sq ℂ (u p).gauge.smooth)).congr_of_eventuallyEq
      (potential_germ Ω hΩ s p)
  refine integral_leeGradient frameΩ potential (hermitianVolume_adapted Ω hΩ)
    ?_ (hermitianVolume_smooth Ω hΩ)
  intro i y hy
  exact smooth_in_chart potential hf
    (((baseMetric Ω hΩ).cover (Module.finBasis ℝ E) (Module.finrank ℂ E)).index i) y hy

variable (h : CompatibleFrames s)

include h u in
theorem torsion_integrable :
    Integrable (fun p => inner ℂ (torsionOperator Ω hΩ s p) ((s p).a (center p)))
      (wedgeVolume Ω hΩ) := by
  let f := fun p => inner ℂ (torsionOperator Ω hΩ s p) ((s p).a (center p))
  have hr : Integrable (fun p => (f p).re) (wedgeVolume Ω hΩ) := by
    have hm : MetricFrames s := ⟨fun p => (u p).gauge.smooth, fun p => (u p).gauge.unitaryX,
      fun p => (u p).gauge.unitaryY⟩
    have hg := (metricTensors Ω hΩ h).hermitian_green (hermitianVolume_adapted Ω hΩ)
      (hermitianVolume_smooth Ω hΩ) hm
    simp only [f, torsionOperator_pair, wedgeVolume_eq_metric hΩ]
    exact hg.intTau.sub hg.intTauBar
  have hi : Integrable (fun p => (f p).im) (wedgeVolume Ω hΩ) :=
    (torsion_im_integral Ω hΩ s u).1
  apply ((hr.ofReal (𝕜 := ℂ)).add ((hi.ofReal (𝕜 := ℂ)).mul_const I)).congr
  exact Eventually.of_forall fun p => re_add_im (f p)

include h u in
theorem torsion_integral_real :
    (∫ p, inner ℂ (torsionOperator Ω hΩ s p) ((s p).a (center p)) ∂wedgeVolume Ω hΩ) =
    ((∫ p, (inner ℂ (torsionOperator Ω hΩ s p) ((s p).a (center p))).re
      ∂wedgeVolume Ω hΩ : ℝ) : ℂ) := by
  have hi := torsion_integrable Ω hΩ s u h
  apply Complex.ext
  · rw [ofReal_re]
    exact (integral_re hi).symm
  · rw [ofReal_im]
    exact (integral_im hi).symm.trans (torsion_im_integral Ω hΩ s u).2

include h u in
/-- The integrated Chern–Lu identity with the full complex L² pairing
of the graded commutator. -/
theorem integrated_complex :
    ((∫ p, (u p).gauge.defectNorm ∂wedgeVolume Ω hΩ : ℝ) : ℂ) =
      ((∫ p, (s p).primeNorm ∂wedgeVolume Ω hΩ : ℝ) : ℂ) +
      (1/2 : ℂ) * ((∫ p, (s p).total ∂wedgeVolume Ω hΩ : ℝ) : ℂ) +
      ∫ p, inner ℂ (torsionOperator Ω hΩ s p) ((s p).a (center p)) ∂wedgeVolume Ω hΩ := by
  rw [torsion_integral_real Ω hΩ s u h, integrated_commutator Ω hΩ s u h]
  push_cast
  rfl

end Torsion
end NonlinearBKNMorphism.ChernLu.Frame
