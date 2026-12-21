import NonlinearBKNMorphism.Geometry.Coupling.ProperCoupling
import NonlinearBKNMorphism.Geometry.Coupling.RealLocalField

/-!
# The comoment on germs over arbitrary open neighborhoods

All three identities are local over the base. The two vertical fields
and the base field need only be given near the relevant fiber.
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

local instance properLocalBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance properLocalRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local notation "E" => B × V

open FiberComoment

def LocalComomentLaws (M : FiberComoment B V P.f) : Prop :=
  ∀ (x : X) (A : (y : X) → TangentSpace 𝓘(ℝ,E) y), M.AdmissibleAt A (P.f x) →
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (M.value A) x ∧
    (∀ v : E, D E B P.f x v = 0 → D E ℝ (M.value A) x v =
      -val (connectionTwo g H) x ![A x,v]) ∧
    (∀ v : (s : S) → TangentSpace 𝓘(ℝ,B) s,
      ContMDiffAt 𝓘(ℝ,B) (𝓘(ℝ,B).prod 𝓘(ℝ,B)) ∞
        (fun s => (⟨s,v s⟩ : TangentBundle 𝓘(ℝ,B) S)) (P.f x) →
      let T := fun y => H.lift y (v (P.f y))
      let Z := mlieBracket 𝓘(ℝ,E) T A
      along P.f Z (P.f x) ∈ M.space (P.f x) ∧
        D E ℝ (M.value A) x (T x) = M.value Z x) ∧
    (∀ T : (y : X) → TangentSpace 𝓘(ℝ,E) y, M.AdmissibleAt T (P.f x) →
      let Z := mlieBracket 𝓘(ℝ,E) T A
      along P.f Z (P.f x) ∈ M.space (P.f x) ∧
        M.value Z x = val (connectionTwo g H) x ![T x,A x])

theorem local_laws_iff (M : FiberComoment B V P.f) :
    LocalComomentLaws P g H M ↔ RelativeLaw g M ∧ M.Parallel H ∧ FiberEquivariant P g H M := by
  rw [relativeLaw_iff (connectionTwo_induces g H),FiberComoment.parallel_iff_field (P := P)]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro r A ha x hx
      have h' := h x A (ha.at_of_mem hx)
      exact ⟨h'.1,h'.2.1⟩
    · intro r A ha v x hv hx
      exact (h x A (ha.at_of_mem hx)).2.2.1 v hv
    · intro r T A ht ha x hx
      exact (h x A (ha.at_of_mem hx)).2.2.2 T (ht.at_of_mem hx)
  rintro ⟨hl,hp,he⟩ x A ha
  obtain ⟨A',ha',hA⟩ := M.extend_at (P := P) ha
  have hx := mem_chart_source B (P.f x)
  have h := hl _ _ ha' x hx
  have hv := M.value_eventuallyEq (x := x) P.smooth.continuous hA
  have hd := hv.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ))
  refine ⟨h.1.congr_of_eventuallyEq hv,?_,?_,?_⟩
  · intro v h₀
    rw [hA.self_of_nhds x rfl]
    exact (DFunLike.congr_fun hd v).trans (h.2 v h₀)
  · intro v h₀
    let T := fun y => H.lift y (v (P.f y))
    have e := along_mlieBracket_congr_right P.smooth.continuous T hA
    have p := hp _ A' ha' v x h₀ hx
    exact ⟨e.symm ▸ p.1, (DFunLike.congr_fun hd (T x)).trans
      (p.2.trans (M.value_congr (x := x) e).symm)⟩
  · intro T ht
    obtain ⟨T',ht',hT⟩ := M.extend_at (P := P) ht
    have e := along_mlieBracket_congr P.smooth.continuous hT hA
    have p := he _ _ _ ht' ha' x hx
    refine ⟨e.symm ▸ p.1,(M.value_congr (x := x) e).trans (p.2.trans ?_)⟩
    rw [hA.self_of_nhds x rfl,hT.self_of_nhds x rfl]

theorem existsUnique_local_comoment [ConnectedSpace Y]
    (hp : IsProperMap P.f) (pres : PreservesFiberForm g H) :
    ∃! M : FiberComoment B V P.f, FiberNormalized P g H M ∧ LocalComomentLaws P g H M := by
  simp_rw [local_laws_iff]
  exact existsUnique_proper_comoment P g H hp pres

end NonlinearBKNMorphism.Coupling.Global
