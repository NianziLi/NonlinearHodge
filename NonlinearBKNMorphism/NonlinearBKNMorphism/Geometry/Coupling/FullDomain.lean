import NonlinearBKNMorphism.Geometry.Coupling.InducedCorrection

/-!
# The full Hamiltonian domain and independence of the extension

For a comoment on all Hamiltonian fields no separate condition on the
curvature is necessary. The closed inducing form supplies a smooth
potential along each fiber. No compactness or normalization is needed.
-/

noncomputable section
open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MetricTensor Graphs.Hamiltonian VectorField MeasureTheory
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

variable (P : ComplexFiberBundleOver B V X S Y)
    (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)

local instance fullDomainBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance fullDomainRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance fullDomainModelMeasure : MeasurableSpace V := borel V
local instance fullDomainFiberMeasure : MeasurableSpace Y := borel Y
local instance fullDomainModelBorel : BorelSpace V := ⟨rfl⟩
local instance fullDomainFiberBorel : BorelSpace Y := ⟨rfl⟩

local notation "E" => B × V


/-- Every smooth vertical field with a smooth potential along a fiber
belongs to the domain on that fiber. The ambient representatives need
only be smooth at points of the chosen fiber. -/
def IncludesHamiltonians (M : FiberComoment B V P.f) : Prop :=
  ∀ (s : S) (A : (x : X) → TangentSpace 𝓘(ℝ,E) x),
    (∀ x, P.f x = s →
      ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
        (fun y => (⟨y,A y⟩ : TangentBundle 𝓘(ℝ,E) X)) x ∧ D E B P.f x (A x) = 0) →
    (∃ h : X → ℝ, ∀ x, P.f x = s →
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ h x ∧
        ∀ v : E, D E B P.f x v = 0 → D E ℝ h x v =
          -val (connectionTwo g H) x ![A x,v]) →
    FiberComoment.along P.f A s ∈ M.space s

variable {M : FiberComoment B V P.f}
    {Ω Ω₀ Ω₁ : Subfibrations.TwoForm (B × V) X}

theorem normalized_includes_hamiltonians (hp : IsProperMap P.f)
    (hn : FiberNormalized P g H M) : IncludesHamiltonians P g H M := by
  rintro s A ha ⟨h,hh⟩
  have : CompactSpace Y := RealFiber.compact P hp s
  let F := RealFiber.slice P g H s
  have hu (y : Y) := (hh _ (F.projects y)).1.mdifferentiableAt (by simp)
  have hf (y : Y) : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E) F.incl y :=
    (F.smooth y).mdifferentiableAt (by simp)
  rw [hn.1]
  apply (F.mem_hamiltonians _).mpr
  refine ⟨fun x => (ha _ x.property).2,h ∘ F.incl,fun y => (hu y).comp y (hf y),?_⟩
  intro y
  unfold D
  rw [mfderiv_comp y (hu y) (hf y)]
  ext v
  exact (hh _ (F.projects y)).2 _ (F.vertical P.smooth y v)

theorem full_curvature_in_domain (full : IncludesHamiltonians P g H M)
    (ind : Induces g H (fun x => bilinear (val Ω x)))
    (hs : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω) :
    CurvatureInDomain H M := by
  intro s a b
  have hx (x : X) (h : P.f x = s) : P.f x ∈ (chartAt B s).source := by
    rw [h]
    exact mem_chart_source _ _
  apply full s (curvatureAxis H s a b)
  · intro x h
    refine ⟨?_,curvature_vertical_at P H (hx x h) a b⟩
    let _ : IsManifold 𝓘(ℝ,E) (minSmoothness ℝ 2) X := by
      simp [minSmoothness,show IsRCLikeNormedField ℝ from inferInstance]
      infer_instance
    let _ : IsManifold 𝓘(ℝ,E) ((⊤ : ℕ∞) + 1) X := by simp; infer_instance
    exact (horizontal_smooth (K := H) (hx x h) a).mlieBracket_vectorField
      (horizontal_smooth (K := H) (hx x h) b) (m := ⊤) (n := ⊤)
      (by simp [minSmoothness,show IsRCLikeNormedField ℝ from inferInstance])
  refine ⟨curvaturePrimitive P H Ω s a b,?_⟩
  intro x h
  have d := closed_curvature_primitive P g H ind hs hc (hx x h) a b
  refine ⟨d.1,?_⟩
  intro v hv
  have hu := curvature_vertical_at P H (hx x h) a b
  have e := (ind.restricts x ⟨_,hu⟩ ⟨v,hv⟩).trans
    ((connectionTwo_induces g H).restricts _ ⟨_,hu⟩ ⟨v,hv⟩).symm
  exact (d.2 v hv).trans (congrArg Neg.neg e)

theorem full_induced_forms_independent [ConnectedSpace Y]
    (ind₀ : Induces g H (fun x => bilinear (val Ω₀ x)))
    (ind₁ : Induces g H (fun x => bilinear (val Ω₁ x)))
    (hs₀ : Subfibrations.SmoothTwo Ω₀) (hc₀ : Subfibrations.ClosedTwo Ω₀)
    (hs₁ : Subfibrations.SmoothTwo Ω₁) (hc₁ : Subfibrations.ClosedTwo Ω₁)
    (law : RelativeLaw g M) (full : IncludesHamiltonians P g H M) :
    ∃! C : X → Coupling.TwoForm B, M.Represents H C ∧
      (∃! ζ₀, Subfibrations.SmoothTwo ζ₀ ∧ Corrects P H Ω₀ C ζ₀) ∧
      (∃! ζ₁, Subfibrations.SmoothTwo ζ₁ ∧ Corrects P H Ω₁ C ζ₁) ∧
      ∀ ζ₀ ζ₁, Corrects P H Ω₀ C ζ₀ → Corrects P H Ω₁ C ζ₁ →
        ∀ u : S → X, ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ u → Function.RightInverse u P.f →
          Subfibrations.pullTwo B u Ω₁ - ζ₁ = Subfibrations.pullTwo B u Ω₀ - ζ₀ := by
  have h := full_curvature_in_domain P g H full ind₀ hs₀ hc₀
  exact ⟨h.form,⟨h.represents,
    induced_forms_independent P g H ind₀ ind₁ hs₀ hc₀ hs₁ hc₁ law h⟩,fun _ he => h.unique he.1⟩

end NonlinearBKNMorphism.Coupling.Global
