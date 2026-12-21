import NonlinearBKNMorphism.Geometry.Subfibrations.Tangential
import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionClosed
import NonlinearBKNMorphism.Geometry.Correspondence.SubmersionSource
import NonlinearBKNMorphism.Cohomology.Sections.ClosedPowerOfClosed

/-!
# Vanishing of the tangential correction on an immersed fiber

The pullback of the ambient form supplies the Kähler measure. In
a unitary frame the difference of the two projected norms is a
Poisson bracket of restricted Hamiltonian potentials. Stokes for the
density-weighted inverse gives both integrability and vanishing.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.Subfibrations

open Coupling.Global Bochner Bochner.SubmersionClosed Transgression

section Compact

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace F] [ChartedSpace V F] [IsManifold 𝓘(ℂ,V) 1 F]
    {Ω : TwoForm V F} (hΩ : Hermitian (baseComplex V F) Ω)

local instance : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V
local instance : IsManifold 𝓘(ℝ,V) ∞ F := Graphs.realBaseSmooth V F

namespace FiberPoisson

variable {a p : F → ℝ} {n : ℕ} {fr : F → Module.Basis (Fin n) ℂ V}

def trace (fr : F → Module.Basis (Fin n) ℂ V) (a p : F → ℝ) : F → ℝ :=
  bracket (fun s i => fr s i) (fun s i => Complex.I • fr s i) a p

include hΩ in
theorem trace_eq (hu : Unitary Ω fr) (a : F → ℝ) (s : F) (y : V)
    (hy : ∀ z, D V ℝ p s z = -val Ω s ![y,z]) :
    trace fr a p s = -D V ℝ a s y := by
  let g := (baseMetric Ω hΩ).form s
  have e := unitary_expansion (fr s) g (hu s) y
  rw [Fintype.sum_sum_type] at e
  have h := congrArg (D V ℝ a s) e
  simp only [map_add, map_sum, map_smul, smul_eq_mul, realFrame, Sum.elim_inl, Sum.elim_inr] at h
  have h₁ (v : V) : D V ℝ p s v = g y (Complex.I • v) := by
    rw [hy]
    let M := Graphs.Hamiltonian.bilinear (val Ω s)
    change -M y v = M y (Complex.I • Complex.I • v)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  have h₂ (v : V) : D V ℝ p s (Complex.I • v) = -g y v := hy _
  rw [trace, bracket, ← h, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h₂, h₁]
  ring

open private field weighted_germ local_smooth divergence_on
  from NonlinearBKNMorphism.Geometry.Correspondence.SubmersionClosed

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] [T2Space F] [CompactSpace F]

theorem compact_stokes (hn : 0 < Module.finrank ℂ V) (hc : ClosedTwo Ω)
    (ha : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) ∞ a) (hp : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) ∞ p) :
    Integrable (trace (unitaryFrame Ω hΩ) a p) (wedgeVolume Ω hΩ) ∧
    (∫ x, trace (unitaryFrame Ω hΩ) a p x ∂wedgeVolume Ω hΩ) = 0 := by
  let b := realReference V
  let g := baseMetric Ω hΩ
  let U := fun x i => unitaryFrame Ω hΩ x i
  let W := fun x i => Complex.I • U x i
  let T := g.atlas b (Module.finrank ℂ V)
  have hu := unitaryFrame_spec Ω hΩ
  have hd := closedPower_of_plots hΩ hu b hn (closedPowerOn_of_closed hΩ.1 hc _)
  let G := powerBalance hΩ hu b hn hd
  have fc := powerFrameCharts hΩ hu b hn hd
  have hT : T.Regular := ⟨fun _ => contMDiffOn_chart, fc.smooth, fc.density⟩
  have hv : ∀ i x, x ∈ (T.patch i).chart.source → ∀ r,
      G.v i x r = D V V (T.patch i).chart x (U x r) := by
    intro i x hx r
    exact (Graphs.GraphVolume.forward_chart T i x hx _).symm.trans
      (congrArg (D V V (T.patch i).chart x) (fc.first i x hx r))
  have hw : ∀ i x, x ∈ (T.patch i).chart.source → ∀ r,
      G.w i x r = D V V (T.patch i).chart x (W x r) := by
    intro i x hx r
    exact (Graphs.GraphVolume.forward_chart T i x hx _).symm.trans
      (congrArg (D V V (T.patch i).chart x) (fc.second i x hx r))
  have h : T.HasDivergence (field U W a p) (bracket U W a p) := by
    constructor
    · intro i j y hy
      refine ContDiffAt.congr_of_eventuallyEq ?_
        (weighted_germ G hT U W hv hw isOpen_univ hp.contMDiffOn i j hy (mem_univ _))
      exact ((local_smooth hT isOpen_univ ha.contMDiffOn i y hy (mem_univ _)).of_le
        (by decide)).mul (G.gradientColumn_smooth i _ j hy
          (local_smooth hT isOpen_univ hp.contMDiffOn i y hy (mem_univ _)))
    intro i x hx
    exact (divergence_on G hT U W hv hw isOpen_univ ha.contMDiffOn hp.contMDiffOn
      i x hx (mem_univ _)).symm
  rw [wedgeVolume_eq_metric, g.volume_basis (Module.finBasis ℝ V) _ b]
  exact h.stokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : F → V →ₗ[ℂ] E) (e : ∀ x v w, val Ω x ![v,w] = symp (L x v) (L x w))
    {X Y : F → E}

include e in
/-- The Hamiltonian vector is needed only pointwise. It is recovered
as the inverse image of the orthogonal tangential projection. -/
theorem tangential_stokes (hn : 0 < Module.finrank ℂ V) (hc : ClosedTwo Ω)
    (ha : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) ∞ a) (hp : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) ∞ p)
    (hX : ∀ x z, D V ℝ a x z = -symp (X x) (L x z))
    (hY : ∀ x z, D V ℝ p x z = -symp (Y x) (L x z)) :
    let d := fun x => tangentialDifference (LinearMap.range (L x)) (X x) (Y x)
    Integrable d (wedgeVolume Ω hΩ) ∧ (∫ x, d x ∂wedgeVolume Ω hΩ) = 0 := by
  let G x := LinearMap.range (L x)
  have h : (fun x => tangentialDifference (G x) (X x) (Y x)) =
      fun x => (-4 : ℝ) * trace (unitaryFrame Ω hΩ) a p x := by
    funext x
    obtain ⟨y,hy⟩ := (G x).starProjection_apply_mem (Y x)
    have h' (z : V) : D V ℝ p x z = -val Ω x ![y,z] := by
      have hz : L x z ∈ G x := ⟨z,rfl⟩
      have eq := tangential_hamiltonian (G x) (Y x) (L x z)
      rw [(Submodule.starProjection_eq_self_iff).mpr hz] at eq
      rw [hY,e,hy,eq]
    rw [tangential_difference, trace_eq hΩ (unitaryFrame_spec Ω hΩ) a x y h', hX, hy,
      tangential_hamiltonian (G x) (X x) (Y x)]
    ring
  obtain ⟨hi,hz⟩ := compact_stokes hΩ hn hc ha hp
  dsimp only
  rw [h,integral_const_mul,hz,mul_zero]
  exact ⟨hi.const_mul _,rfl⟩

end FiberPoisson
end Compact

variable {V W F M E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace F] [ChartedSpace V F] [TopologicalSpace M] [ChartedSpace W M]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u : F → M} {Ω : TwoForm W M}

/-- A fiber immersion expressed in pointwise unitary frames of the target.
Only the differential of the map needs to be complex linear in these frames.
No regularity of the frame is required. -/
structure ImmersedFiber (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℂ V] [ChartedSpace V F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : F → M) (Ω : TwoForm W M) where
  smooth : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,W) ∞ u
  injective : ∀ x, Function.Injective (D V W u x)
  frame : F → W ≃ₗ[ℝ] E
  unitary : ∀ x v w, val Ω (u x) ![v,w] = symp (frame x v) (frame x w)
  tangent : F → V →ₗ[ℂ] E
  tangent_eq : ∀ x z, tangent x z = frame x (D V W u x z)
  form_smooth : SmoothTwo Ω
  closed : ClosedTwo Ω

namespace ImmersedFiber

variable (U : ImmersedFiber V E u Ω)

theorem induced (x : F) (v w : V) :
    val (pullTwo V u Ω) x ![v,w] = symp (U.tangent x v) (U.tangent x w) := by
  rw [U.tangent_eq,U.tangent_eq,← U.unitary]
  exact pullTwo_apply Ω u x v w

theorem tangent_injective (x : F) : Function.Injective (U.tangent x) := by
  intro v w h
  rw [U.tangent_eq,U.tangent_eq] at h
  exact U.injective x (U.frame x |>.injective h)

variable [IsScalarTower ℝ ℂ V]

include U in
theorem hermitian : Hermitian (baseComplex V F) (pullTwo V u Ω) := by
  refine ⟨SmoothTwo.pull U.smooth U.form_smooth, ?_, ?_⟩
  · intro x
    change ∀ v w : V, val (pullTwo V u Ω) x ![Complex.I • v,Complex.I • w] =
      val (pullTwo V u Ω) x ![v,w]
    intro v w
    rw [U.induced,U.induced,map_smul,map_smul,symp,symp,inner_smul_left,
      inner_smul_right,Complex.conj_I,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  · rintro ⟨x,v⟩ hv
    change (show V from v) ≠ 0 at hv
    change 0 < val (pullTwo V u Ω) x ![(show V from v),Complex.I • (show V from v)]
    rw [U.induced,map_smul,symp_I,← RCLike.re_to_complex,inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr
      ((map_ne_zero_iff (U.tangent x) (U.tangent_injective x)).mpr hv))

/-- A Hamiltonian on the ambient fiber with the sign convention
`dh = -ι_X Ω`. The identity is needed only along the immersion. -/
structure Potential (H : M → ℝ) (X : F → W) : Prop where
  smooth : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ) ∞ H
  eq : ∀ x z, D W ℝ H (u x) z = -val Ω (u x) ![X x,z]

variable {H K : M → ℝ} {X Y : F → W}

omit [IsScalarTower ℝ ℂ V] in
theorem pull_hamiltonian (h : Potential (u := u) (Ω := Ω) H X) (x : F) (z : V) :
    D V ℝ (H ∘ u) x z = -symp (U.frame x (X x)) (U.tangent x z) := by
  have e : D V ℝ (H ∘ u) x = (D W ℝ H (u x)).comp (D V W u x) :=
    mfderiv_comp x ((h.smooth (u x)).mdifferentiableAt (by simp))
      ((U.smooth x).mdifferentiableAt (by simp))
  rw [e,ContinuousLinearMap.comp_apply,h.eq,U.tangent_eq,U.unitary]

variable [FiniteDimensional ℂ V]

def correction (X Y : F → W) (x : F) : ℝ :=
  tangentialDifference (LinearMap.range (U.tangent x)) (U.frame x (X x)) (U.frame x (Y x))

variable [IsManifold 𝓘(ℂ,V) 1 F]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] [T2Space F] [CompactSpace F]

theorem direction_stokes (hX : Potential (u := u) (Ω := Ω) H X)
    (hY : Potential (u := u) (Ω := Ω) K Y) :
    let μ := wedgeVolume (pullTwo V u Ω) U.hermitian
    Integrable (U.correction X Y) μ ∧ (∫ x, U.correction X Y x ∂μ) = 0 := by
  by_cases hn : 0 < Module.finrank ℂ V
  · exact FiberPoisson.tangential_stokes U.hermitian U.tangent U.induced hn
      (ClosedTwo.pull U.smooth U.closed) (hX.smooth.comp U.smooth) (hY.smooth.comp U.smooth)
      (U.pull_hamiltonian hX) (U.pull_hamiltonian hY)
  have hzero : Subsingleton V := Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos hn)
  have h (x : F) : LinearMap.range (U.tangent x) = ⊥ := by
    apply LinearMap.range_eq_bot.mpr
    ext v
    rw [Subsingleton.elim v 0,map_zero,map_zero]
  have hz : U.correction X Y = 0 := by
    funext x
    simp [correction,h,tangentialDifference]
  rw [hz]
  exact ⟨integrable_zero _ _ _, integral_zero _ _⟩

/-- The fiber integral of the complete scaled trace is zero for every
horizontal scale. No integrability or flow assumptions enter the statement. -/
theorem split_stokes {n : ℕ} {X Y : Fin n → F → W} {H K : Fin n → M → ℝ}
    (hX : ∀ i, Potential (u := u) (Ω := Ω) (H i) (X i))
    (hY : ∀ i, Potential (u := u) (Ω := Ω) (K i) (Y i))
    (l : ℝ) :
    let μ := wedgeVolume (pullTwo V u Ω) U.hermitian
    let d := fun x => l⁻¹ * ∑ i, U.correction (X i) (Y i) x
    Integrable d μ ∧ (∫ x, d x ∂μ) = 0 := by
  have h (i : Fin n) := U.direction_stokes (hX i) (hY i)
  dsimp only
  constructor
  · exact (integrable_finsetSum _ fun i _ => (h i).1).const_mul _
  · rw [integral_const_mul,integral_finsetSum _ fun i _ => (h i).1,
      Finset.sum_eq_zero (fun i _ => (h i).2),mul_zero]

end ImmersedFiber
end NonlinearBKNMorphism.Subfibrations

