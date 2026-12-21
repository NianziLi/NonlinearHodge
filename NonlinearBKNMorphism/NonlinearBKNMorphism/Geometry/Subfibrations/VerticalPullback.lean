import NonlinearBKNMorphism.Geometry.Subfibrations.VerticalForms
import NonlinearBKNMorphism.Geometry.Correspondence.SymplecticPreservation

/-!
# Pulling back a fiberwise Kähler form along a map of families

It is enough that the actual differential maps vertical vectors to
vertical vectors. No regularity of the base differential is required.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.VerticalForms

open Graphs Graphs.Hamiltonian Coupling Coupling.Global Filter
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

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
  {P : ComplexFiberBundleOver B V X S Y}

local notation "E" => B × V
local notation "Iₑ" => 𝓘(ℝ, B × V)


universe v' w' z'

variable {C W : Type u} {Z : Type v'} {T : Type w'} {U : Type z'}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedSpace ℂ C]
  [IsScalarTower ℝ ℂ C] [FiniteDimensional ℂ C]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (C × W) Z] [IsManifold 𝓘(ℝ, C × W) ∞ Z]
  [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
  [ChartedSpace C T] [IsManifold 𝓘(ℂ, C) 1 T]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {Q : ComplexFiberBundleOver C W Z T U}
  [IsManifold 𝓘(ℝ,B) ∞ S] [IsManifold 𝓘(ℝ,C) ∞ T]

local notation "F" => C × W
local notation "Iᶠ" => 𝓘(ℝ,C × W)

private theorem fst_zero (q : RelativeChart P) {x : X} (hx : x ∈ q.c.source)
    (v : verticalSpace B V P.f x) : (D E E q.c x v.val).1 = 0 := by
  have h : D E B P.f x v.val = 0 := v.property
  exact (q.fst _ hx v.val).trans ((congrArg (D B B (chartAt B q.a) (P.f x)) h).trans (map_zero _))

private theorem metric_skew (g : FiberwiseKahlerMetric Q) (a : RelativeChart Q)
    {A : Coeff C W} {z : Z} (hz : z ∈ a.c.source) (h : Reads a g.omegaRel.form A z)
    (i j : W) : A (a.c z) i j = -A (a.c z) j i := by
  obtain ⟨v,hv⟩ := coords_onto a hz i
  obtain ⟨w,hw⟩ := coords_onto a hz j
  have ha := g.omegaRel.alternating z (v+w)
  simp only [map_add,LinearMap.add_apply,g.omegaRel.alternating,zero_add,add_zero] at ha
  rw [h v w,h w v,hv,hw] at ha
  linarith only [ha]

omit [IsManifold 𝓘(ℝ,C) ∞ T] in
private theorem coord_derivative (u : X → Z)
    (L : ∀ y, verticalSpace B V P.f y →ₗ[ℝ] verticalSpace C W Q.f (u y))
    (hu : ContMDiff Iₑ Iᶠ ∞ u)
    (hL : ∀ y v, (L y v).val = D E F u y v.val)
    (q : RelativeChart P) (a : RelativeChart Q)
    {x : X} (hx : x ∈ q.c.source) (hz : u x ∈ a.c.source)
    (v : verticalSpace B V P.f x) :
    fderiv ℝ (a.c ∘ u ∘ q.c.symm) (q.c x) (0,(D E E q.c x v.val).2) =
      D F F a.c (u x) (L x v).val := by
  let f := a.c ∘ u ∘ q.c.symm
  have h : f ∘ q.c =ᶠ[𝓝 x] a.c ∘ u := by
    filter_upwards [q.c.open_source.eventually_mem hx] with y hy
    simp only [f,Function.comp_apply,q.c.left_inv hy]
  have d : MDifferentiableAt Iₑ Iᶠ (a.c ∘ u) x :=
    MDifferentiableAt.comp x (a.fd _ hz) ((hu x).mdifferentiableAt (by simp))
  have df : MDifferentiableAt Iₑ Iᶠ f (q.c x) :=
    MDifferentiableAt.comp (f := ⇑q.c.symm) (g := a.c ∘ u) (q.c x) (by rw [q.c.left_inv hx]; exact d)
      (q.idiff _ (q.c.map_source hx))
  have de := h.mfderiv_eq (I := Iₑ) (I' := Iᶠ)
  rw [mfderiv_comp x df (q.fd x hx),mfderiv_eq_fderiv,
    mfderiv_comp x (a.fd _ hz) ((hu x).mdifferentiableAt (by simp))] at de
  have eq : (0,(D E E q.c x v.val).2) = D E E q.c x v.val :=
    Prod.ext (fst_zero q hx v).symm rfl
  rw [eq,hL]
  exact DFunLike.congr_fun de v.val

theorem regular_pull (P : ComplexFiberBundleOver B V X S Y)
    (Q : ComplexFiberBundleOver C W Z T U) (g : FiberwiseKahlerMetric Q) (u : X → Z)
    (L : ∀ y, verticalSpace B V P.f y →ₗ[ℝ] verticalSpace C W Q.f (u y))
    (hu : ContMDiff Iₑ Iᶠ ∞ u)
    (hL : ∀ y v, (L y v).val = D E F u y v.val) :
    Regular P (fun x => (g.omegaRel.form (u x)).compl₁₂ (L x) (L x)) := by
  intro q x hx
  obtain ⟨a,hz⟩ := RelativeChart.cover Q (u x)
  obtain ⟨A,ha,hc,hA⟩ := regular_metric g a _ hz
  let f := a.c ∘ u ∘ q.c.symm
  have hf (y : X) (hy : y ∈ q.c.source) : f (q.c y) = a.c (u y) := by
    simp only [f,Function.comp_apply,q.c.left_inv hy]
  have da := (a.forward.contMDiffAt (a.c.open_source.mem_nhds hz)).comp x (hu x)
  have df : ContDiffAt ℝ ∞ f (q.c x) := by
    apply ContMDiffAt.contDiffAt
    exact da.comp_of_eq (q.inverse.contMDiffAt
      (q.c.open_target.mem_nhds (q.c.map_source hx))) (q.c.left_inv hx)
  have hs := metric_skew g a hz hA.self_of_nhds
  rw [← hf x hx] at ha hc hs
  refine ⟨pull f A,pull_smooth df ha,pull_cyclic df ha ?_ hs hc,?_⟩
  · intro i
    obtain ⟨v,hv⟩ := coords_onto q hx i
    have d := coord_derivative (P := P) (Q := Q) u L hu hL q a hx hz v
    rw [hv] at d
    exact (congrArg Prod.fst d).trans (fst_zero a hz _)
  · filter_upwards [q.c.open_source.eventually_mem hx,
      (hu x).continuousAt.eventually (a.c.open_source.eventually_mem hz),
      (hu x).continuousAt.eventually hA] with y hy he h
    intro v w
    have d (r : verticalSpace B V P.f y) :
        verticalD f (q.c y) (D E E q.c y r.val).2 = (D F F a.c (u y) (L y r).val).2 :=
      congrArg Prod.snd (coord_derivative (P := P) (Q := Q) u L hu hL q a hy he r)
    rw [pull_apply,d,d,hf y hy]
    exact h (L y v) (L y w)

end NonlinearBKNMorphism.Subfibrations.VerticalForms
