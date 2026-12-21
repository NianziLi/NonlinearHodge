import NonlinearBKNMorphism.Examples.Subfibrations.CurveKahler
import NonlinearBKNMorphism.Examples.Subfibrations.FiniteCurveMap
import NonlinearBKNMorphism.Examples.Subfibrations.ProductLift

/-!
# Example 5.28 for a nonconstant map of compact Riemann surfaces

The finite map may ramify. The bundle, its connection, its relative
Kähler form and the correction are specified on the whole product.
All assertions about lifts use the definitions for arbitrary relative
dimension zero subfibrations.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subexamples.MultiSection
open Coupling Sections Graphs Graphs.Hamiltonian Bochner
open scoped Manifold ContDiff

variable {M S Y : Type*} {E : Type}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) 1 M]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ,E) 1 Y] [FiniteDimensional ℂ E] [Nonempty Y]
    {ΩY : Subfibrations.TwoForm E Y}

attribute [local instance] curveCharts curveProductManifold productFiberReal productFiniteReal

local notation "R" => productConnection S Y E

/-- The geometry used in the multisection test. The horizontal
distribution is determined by the form. Its curvature and the
horizontal correction both vanish. -/
structure ProductGeometry (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ,ℂ) 1 S] (ΩY : Subfibrations.TwoForm E Y) : Prop where
  smooth : Subfibrations.SmoothTwo (productForm S ΩY)
  closed : Subfibrations.ClosedTwo (productForm S ΩY)
  type : Subfibrations.TypeEleven (baseComplex (ℂ × E) (S × Y)) (productForm S ΩY)
  positive : ∀ (x : S × Y) (v : E), v ≠ 0 →
    0 < Global.val (productForm S ΩY) x ![(0,v),(0,Complex.I • v)]
  horizontal : ∀ (x : S × Y) (v : ℂ × E),
    (∀ b : E, Global.val (productForm S ΩY) x ![v,(0,b)] = 0) ↔
      v = (productConnection S Y E).lift x v.1
  curvature : ∀ (r : S) (x : S × Y), x.1 ∈ (chartAt ℂ r).source → ∀ (a b : ℂ),
    Global.curvatureAxis (productConnection S Y E) r a b x = 0
  harmonic : ∀ (s : S) (y : Y), (zeroHiggsCharts (productConnection S Y E) s y).Harmonic
  hamiltonian : (trivialComoment S Y E).HamiltonianLaw (productForm S ΩY)
  parallel : (trivialComoment S Y E).Parallel (productConnection S Y E)
  represents : (trivialComoment S Y E).Represents (productConnection S Y E) 0
  correction : ∀ ζ : Subfibrations.TwoForm ℂ S,
    (∀ (x : S × Y) (a b : ℂ),
      Global.val (productForm S ΩY) x
        ![(productConnection S Y E).lift x a,(productConnection S Y E).lift x b] =
      Global.val ζ x.1 ![a,b]) ↔ ζ = 0

variable (S) in
theorem productGeometry (hY : Subfibrations.Hermitian (baseComplex E Y) ΩY)
    (hc : Subfibrations.ClosedTwo ΩY) : ProductGeometry S ΩY := by
  obtain ⟨hs,hc',ht,hp⟩ := product_geometry S hY hc
  exact ⟨hs,hc',ht,hp,horizontal_iff hY,product_flat,product_harmonic,
    trivial_hamiltonian _,trivial_parallel,zero_curvature_potential,product_correction ΩY⟩

variable [T2Space S] [SecondCountableTopology S] [T2Space Y] [SecondCountableTopology Y]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ConnectedSpace M]
    {π : M → S} {u : M → Y} {Ω : Subfibrations.TwoForm ℂ M}

local notation "P" => productBundle S Y E

/-- Both tests on a graph, for any Hermitian form on the compact
source curve. The same degree is obtained with every unitary frame. -/
theorem lift_example528 (hY : Subfibrations.Hermitian (baseComplex E Y) ΩY)
    (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π)
    (hΩ : Subfibrations.Hermitian (baseComplex ℂ M) Ω)
    (hu : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ u) :
    let L := graphLift hπ hu
    let d := L.exteriorDegree (productForm S ΩY) 0 Ω hΩ
    let τ := Subfibrations.pullTwo ℂ u ΩY
    let hg := L.IsHiggs (productHiggs S Y E)
    let hf := L.IsFlat (realHorizontal P R)
    Subfibrations.IsCompleteKahler Ω ∧
    (∃ e : M → Module.Basis (Fin 1) ℂ ℂ, Unitary Ω e) ∧
    (∀ e : M → Module.Basis (Fin 1) ℂ ℂ, Unitary Ω e → productDegree hΩ hY π u e = d) ∧
    d = curveIntegral Ω hΩ (Subfibrations.pullTwo ℂ L.u (productForm S ΩY)) ∧
    d = curveIntegral Ω hΩ τ ∧
    (hg ↔ MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) u) ∧
    (hf ↔ ∀ x y, u x = u y) ∧
    (hg → Subfibrations.TypeEleven (baseComplex ℂ M) τ ∧
      (∀ x (a : ℂ), 0 ≤ Global.val τ x ![a,Complex.I • a]) ∧
      0 ≤ d ∧ (d = 0 ↔ τ = 0) ∧ (τ = 0 ↔ ∀ x, D (E := E) u x = 0) ∧
      (d = 0 ↔ ∀ x y, u x = u y)) ∧
    (hf ↔ hg ∧ d = 0) := by
  obtain ⟨e,he,_⟩ := curve_frame hΩ
  have hd := graphLift_degree hπ hu hΩ ΩY
  obtain ⟨hi,hg,hf,hge,heq⟩ := global_example528 hΩ hY π hπ u hu
  have hg' := graphLift_higgs hπ hu
  have hf' := graphLift_flat hπ hu
  refine ⟨complete_curve hΩ,⟨e,he⟩,?_,hd,hd.trans hi,hg',hf',?_,?_⟩
  · intro b hb
    exact (productDegree_eq hY π u hΩ ((Suspension.real_smooth hπ).mdifferentiable (by simp))
      (hu.mdifferentiable (by simp)) hb).trans hd.symm
  · intro hl
    have h := hg.mpr (hg'.mp hl)
    obtain ⟨ht,hp⟩ := pull_semipositive hY u hu h
    obtain ⟨hz,hD⟩ := curve_zero_iff hΩ hY u hu h
    refine ⟨ht,fun x a => (hp x a).1,?_,?_,hD,?_⟩
    · exact hd.symm ▸ (hge h).1
    · rw [hd,hi]; exact hz
    · exact hd.symm ▸ (hge h).2
  · rw [hf',hg',hd,← hf,← hg]
    exact heq

variable [CompactSpace S] [ConnectedSpace S]

/-- Existence and both implications in Example 5.28, for every
nonconstant holomorphic projection. One may either take the complete
metric dominating the given base metric or use any other Hermitian
form on the source. -/
theorem curve_example528 (hY : Subfibrations.Hermitian (baseComplex E Y) ΩY)
    (hc : Subfibrations.ClosedTwo ΩY)
    {ΩS : Subfibrations.TwoForm ℂ S} (hS : Subfibrations.Hermitian (baseComplex ℂ S) ΩS)
    (hπ : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) π) (hne : ∃ x y, π x ≠ π y) :
    ProductGeometry S ΩY ∧ IsOpenMap π ∧ Function.Surjective π ∧
    (∀ s : S, (π ⁻¹' {s}).Finite) ∧ Subfibrations.LocallySemiFinite π ∧
    Nonempty ({v : M → Y // ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ v} ≃
      {w : M → S × Y // ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ × E) ∞ w ∧ (P).f ∘ w = π}) ∧
    (∃ σ : Subfibrations.TwoForm ℂ M, Subfibrations.Hermitian (baseComplex ℂ M) σ ∧
      Subfibrations.IsCompleteKahler σ ∧ ClosedPowerOn σ (Module.finrank ℂ ℂ - 1) ∧
      ∀ z, Subfibrations.diagonal (baseComplex ℂ M) (Subfibrations.pullTwo ℂ π ΩS) z ≤
        Subfibrations.diagonal (baseComplex ℂ M) σ z) ∧
    ∀ (σ : Subfibrations.TwoForm ℂ M) (hσ : Subfibrations.Hermitian (baseComplex ℂ M) σ)
      (v : M → Y) (hv : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ v),
    let L := graphLift hπ hv
    let d := L.exteriorDegree (productForm S ΩY) 0 σ hσ
    let hg := L.IsHiggs (productHiggs S Y E)
    let hf := L.IsFlat (realHorizontal P R)
    d = curveIntegral σ hσ (Subfibrations.pullTwo ℂ L.u (productForm S ΩY)) ∧
    d = curveIntegral σ hσ (Subfibrations.pullTwo ℂ v ΩY) ∧
    (hg ↔ MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) v) ∧
    (hf ↔ ∀ x y, v x = v y) ∧
    (hg → 0 ≤ d ∧ (d = 0 ↔ ∀ x y, v x = v y)) ∧
    (hf ↔ hg ∧ d = 0) := by
  obtain ⟨hop,hs,hf⟩ := finite_curve_map hπ hne
  have hl := Subfibrations.locallySemiFinite_of_proper hπ.continuous.isProperMap hf
  refine ⟨productGeometry S hY hc,hop,hs,hf,hl,
    ⟨graphEquiv π (E := E) (Suspension.real_smooth hπ)⟩,
    dominating_curve_kahler hπ hl hS,?_⟩
  intro σ hσ v hv
  obtain ⟨_,_,_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := lift_example528 hY hπ hσ hv
  exact ⟨h₁,h₂,h₃,h₄,fun hg => ⟨(h₅ hg).2.2.1,(h₅ hg).2.2.2.2.2⟩,h₆⟩

end NonlinearBKNMorphism.Subexamples.MultiSection
