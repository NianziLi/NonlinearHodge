import NonlinearBKNMorphism.Analysis.Vanishing.Degree
import NonlinearBKNMorphism.Analysis.Vanishing.Hermitian
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Potential identity and rigidity

The input is a system of compatible charts along the section. The
coordinate expression of the form on the total space is the Levi form
of φ. Its restriction to a section is computed, not assumed. The frame
in the chart can be continuous even when the global choice of a unitary
basis in each tangent space is discontinuous.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing

open MeasureTheory NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Bochner
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z} {n : ℕ}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  (g : FiberwiseKahlerMetric P) (u : SmoothSection B V P.f)
  (H : RealConnection B V P.f)
  (W : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)
  (fr : S → Module.Basis (Fin n) ℂ B)

open Filter Topology Complex

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]

attribute [local instance] realSpace

def baseD (c : OpenPartialHomeomorph S E) (y : E) : E →ₗ[ℝ] B :=
  (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B) c.symm y).toLinearMap

def targetD (d : OpenPartialHomeomorph X F) (x : X) : RealT B V x →ₗ[ℝ] F :=
  (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, F) d x).toLinearMap

/-- A local unitary frame for the given base metric in compatible complex
coordinates on the base and total space. The inverse base chart is
complex-linear on tangent vectors. The differential of the total chart
intertwines the horizontal and vertical complex structures with i. -/
structure PotentialChart (φ : X → ℝ) (c : OpenPartialHomeomorph S E)
    (d : OpenPartialHomeomorph X F) (e : E → Module.Basis (Fin n) ℂ E)
    (b : E → Module.Basis (Fin n) ℂ B) : Prop where
  image : ∀ y ∈ c.target, u.map (c.symm y) ∈ d.source
  base : ∀ y ∈ c.target, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, B) 2 c.symm y
  total : ∀ x ∈ d.source, ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, F) 2 d x
  baseI : ∀ y ∈ c.target, ∀ v : E,
    baseD (B := B) c y (I • v) =
      I • (baseD (B := B) c y v : B)
  horizontalI : ∀ x ∈ d.source, ∀ v : B,
    targetD (B := B) (V := V) d x (H.lift x (I • v)) =
      I • (targetD (B := B) (V := V) d x (H.lift x v) : F)
  verticalI : ∀ x ∈ d.source, ∀ a : verticalSpace B V P.f x,
    targetD (B := B) (V := V) d x (P.J x a).val =
      I • (targetD (B := B) (V := V) d x a.val : F)
  regular : ∀ x ∈ d.source, ContDiffAt ℝ 2 (φ ∘ d.symm) (d x)
  potential : ∀ x ∈ d.source, ∀ a b : RealT B V x,
    targetD (B := B) (V := V) d x b =
      I • (targetD (B := B) (V := V) d x a : F) →
    W x a b = levi (φ ∘ d.symm) (d x) (targetD (B := B) (V := V) d x a : F)
  frame : ∀ y ∈ c.target, ∀ i,
    (baseD (B := B) c y (e y i) : B) = b y i
  continuous : ∀ y ∈ c.target, ∀ i, ContinuousAt (fun z => e z i) y
  sameMetric : ∀ y ∈ c.target, ∀ A : B →ₗ[ℝ] B →ₗ[ℝ] ℝ, A.IsAlt →
    contraction (b y) (fun a b => A a b) = contraction (fr (c.symm y)) (fun a b => A a b)

variable {φ : X → ℝ} {c : OpenPartialHomeomorph S E}
    {d : OpenPartialHomeomorph X F} {e : E → Module.Basis (Fin n) ℂ E}
    {b : E → Module.Basis (Fin n) ℂ B}
    (ch : PotentialChart (P := P) u H W fr φ c d e b)
    (hu : HolomorphicSection (P := P) u H)

include ch in
theorem coordinate_derivative {y : E} (hy : y ∈ c.target) (v : E) :
    fderiv ℝ (d ∘ u.map ∘ c.symm) y v =
      targetD (B := B) (V := V) d (u.map (c.symm y))
        (du u (c.symm y) (baseD (B := B) c y v)) := by
  have ha := (ch.base y hy).mdifferentiableAt (by norm_num)
  have hb := (u.smooth (c.symm y)).mdifferentiableAt (by simp)
  have hd := (ch.total _ (ch.image y hy)).mdifferentiableAt (by norm_num)
  have he := mfderiv_comp y (f := u.map ∘ c.symm) hd (hb.comp y ha)
  rw [mfderiv_eq_fderiv, mfderiv_comp y hb ha] at he
  exact DFunLike.congr_fun he v

include ch hu in
theorem chart_differential_complex {y : E} (hy : y ∈ c.target) (v : B) :
    targetD (B := B) (V := V) d (u.map (c.symm y)) (du u (c.symm y) (I • v)) =
      I • (targetD (B := B) (V := V) d (u.map (c.symm y)) (du u (c.symm y) v) : F) := by
  let s := c.symm y
  have hd (t : B) : du u s t = H.lift (u.map s) t + (partialReal P u H s t).val := by
    have h := derivative_decomposition P u H s t
    rw [hu s t, add_zero] at h
    rw [h, realDerivative_apply, add_sub_cancel]
  change targetD (B := B) (V := V) d (u.map s) (du u s (I • v)) = I • targetD (B := B) (V := V) d (u.map s) (du u s v)
  rw [hd (I • v), hd v, partialReal_complex, map_add, map_add,
    ch.horizontalI _ (ch.image y hy), ch.verticalI _ (ch.image y hy), smul_add]

include ch hu in
theorem section_coordinate_CR {y : E} (hy : y ∈ c.target) (v : E) :
    fderiv ℝ (d ∘ u.map ∘ c.symm) y (I • v) =
      I • fderiv ℝ (d ∘ u.map ∘ c.symm) y v := by
  rw [coordinate_derivative u H W fr ch hy, coordinate_derivative u H W fr ch hy,
    ch.baseI y hy]
  exact chart_differential_complex u H W fr ch hu hy _


include ch in
theorem coordinate_smooth {y : E} (hy : y ∈ c.target) :
    ContDiffAt ℝ 2 (d ∘ u.map ∘ c.symm) y := by
  have hu₂ := (u.smooth (c.symm y)).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hd := ch.total _ (ch.image y hy)
  exact (hd.comp y (hu₂.comp y (ch.base y hy))).contDiffAt

include ch in
theorem coordinate_potential {y : E} (hy : y ∈ c.target) :
    (φ ∘ u.map) ∘ c.symm =ᶠ[𝓝 y] (φ ∘ d.symm) ∘ (d ∘ u.map ∘ c.symm) := by
  filter_upwards [c.open_target.mem_nhds hy] with z hz
  simp only [Function.comp_apply, d.left_inv (ch.image z hz)]

include ch hu in
theorem pulled_levi {y : E} (hy : y ∈ c.target) (i : Fin n) :
    levi ((φ ∘ u.map) ∘ c.symm) y (e y i) =
      sectionForm u W (c.symm y) (b y i) (I • b y i) := by
  have hr : ContDiffAt ℝ 2 (φ ∘ d.symm) ((d ∘ u.map ∘ c.symm) y) :=
    ch.regular _ (ch.image y hy)
  have hc : ∀ᶠ z in 𝓝 y, ∀ v : E, fderiv ℝ (d ∘ u.map ∘ c.symm) z (I • v) =
      I • fderiv ℝ (d ∘ u.map ∘ c.symm) z v := by
    filter_upwards [c.open_target.mem_nhds hy] with z hz
    exact section_coordinate_CR u H W fr ch hu hz
  rw [levi_congr (coordinate_potential u H W fr ch hy),
    levi_comp_real (coordinate_smooth u H W fr ch hy) hr hc,
    coordinate_derivative u H W fr ch hy, ch.frame y hy]
  exact (ch.potential _ (ch.image y hy) _ _
    (chart_differential_complex u H W fr ch hu hy (b y i))).symm

include ch hu in
/-- Lemma (potential_identity). -/
theorem potential_identity (hW : Induces g H W) {y : E} (hy : y ∈ c.target) :
    laplacian ((φ ∘ u.map) ∘ c.symm) y (e y) =
      partialSq g u H (fr (c.symm y)) (c.symm y) +
        horizontalTrace (P := P) H W fr (u.map (c.symm y)) := by
  rw [← holomorphic_trace_identity g u H W fr hW hu]
  unfold laplacian
  simp only [pulled_levi u H W fr ch hu hy]
  exact ch.sameMetric y hy ((W (u.map (c.symm y))).compl₁₂ (du u (c.symm y)) (du u (c.symm y)))
    (fun a => hW.alternating _ (du u (c.symm y) a))


variable [CompactSpace S] [ConnectedSpace S] [ProperSpace E]
    (hφ : Continuous φ)
    (atlas : ∀ s : S, ∃ (c : OpenPartialHomeomorph S E) (d : OpenPartialHomeomorph X F)
      (e : E → Module.Basis (Fin n) ℂ E) (b : E → Module.Basis (Fin n) ℂ B),
      s ∈ c.source ∧ PotentialChart (P := P) u H W fr φ c d e b)
    (hW : Induces g H W)

include hu atlas hφ hW in
/-- In local coordinates subharmonicity follows from positivity of the
vertical metric and of the horizontal trace along the image. -/
theorem potential_constant
    (hpos : ∀ s, 0 ≤ horizontalTrace (P := P) H W fr (u.map s)) :
    ∃ a, ∀ s, φ (u.map s) = a := by
  apply compact_hermitian_maximum (E := E) (n := n) (f := φ ∘ u.map)
    (hφ.comp u.smooth.continuous)
  intro p
  obtain ⟨c,d,e,b,hp,ch⟩ := atlas p
  refine ⟨c, e, hp, ?_⟩
  intro y hy
  refine ⟨?_, ch.continuous y hy, ?_⟩
  · have hr : ContDiffAt ℝ 2 (φ ∘ d.symm) ((d ∘ u.map ∘ c.symm) y) :=
      ch.regular _ (ch.image y hy)
    exact (hr.comp y (coordinate_smooth u H W fr ch hy)).congr_of_eventuallyEq
      (coordinate_potential u H W fr ch hy)
  · rw [potential_identity g u H W fr ch hu hW hy]
    exact add_nonneg (partialSq_nonneg g u H _ _) (hpos _)

include hu atlas hφ hW in
/-- Theorem (potential_rigidity). No closedness of the base form is
assumed. The converse is `horizontal_holomorphic`. -/
theorem potential_rigidity
    (hpos : ∀ s, 0 ≤ horizontalTrace (P := P) H W fr (u.map s)) :
    IsFlat u H ∧ Set.range u.map ⊆ (horizontalTrace (P := P) H W fr) ⁻¹' {0} := by
  obtain ⟨a, ha⟩ := potential_constant g u H W fr hu hφ atlas hW hpos
  have h (s : S) : partialSq g u H (fr s) s = 0 ∧
      horizontalTrace (P := P) H W fr (u.map s) = 0 := by
    obtain ⟨c,d,e,b,hs,ch⟩ := atlas s
    have h₁ := potential_identity g u H W fr ch hu hW (c.map_source hs)
    rw [c.left_inv hs] at h₁
    have h₂ : ((φ ∘ u.map) ∘ c.symm) =ᶠ[𝓝 (c s)] fun _ => a :=
      Filter.Eventually.of_forall fun y => ha (c.symm y)
    simp only [laplacian, levi_of_constant h₂, Finset.sum_const_zero] at h₁
    exact (add_eq_zero_iff_of_nonneg (partialSq_nonneg g u H _ _) (hpos _)).mp h₁.symm
  refine ⟨(horizontal_iff_zero g u H fr hu).mpr (fun s => (h s).1), ?_⟩
  rintro _ ⟨s, rfl⟩
  exact (h s).2

include atlas hφ hW in
/-- Strict positivity excludes a holomorphic section. -/
theorem no_holomorphic_section
    (hpos : ∀ x, 0 < horizontalTrace (P := P) H W fr x) :
    ¬ HolomorphicSection (P := P) u H := by
  intro hh
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  have hz := (potential_rigidity g u H W fr hh hφ atlas hW (fun s => (hpos _).le)).2
  exact (hpos (u.map s)).ne' (hz ⟨s, rfl⟩)

end NonlinearBKNMorphism.Vanishing
