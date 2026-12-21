import NonlinearBKNMorphism.Examples.Subfibrations.CurvedCharts

/-!
# Geometric Hamiltonian data on each product fiber

The charts cover the entire fiber. The two coefficient fields vanish,
as does the subalgebra of vertical Hamiltonian vector fields. The
curvature condition follows from the Lie bracket on the total space.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subexamples.MultiSection
open Coupling Coupling.LocalField Sections Graphs Graphs.Hamiltonian Bochner TopologicalSpace
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open scoped Manifold ContDiff

variable {S Y : Type*} {E : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ,ℂ) 1 S]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ,E) 1 Y] [FiniteDimensional ℂ E] [Nonempty Y]
    [T2Space S] [SecondCountableTopology S] [T2Space Y] [SecondCountableTopology Y]

attribute [local instance] curveCharts curveProductManifold productFiberReal productFiniteReal
  productBaseSmooth

local notation "P" => productBundle S Y E
local notation "R" => productConnection S Y E
local notation "A₀" => ℂ × E


attribute [local instance] diskSelf
open VectorField
variable {O : Opens ℂ}
    {ΩY : Subfibrations.TwoForm E Y}
    (hY : Subfibrations.Hermitian (baseComplex E Y) ΩY)
    (hc : Subfibrations.ClosedTwo ΩY)

local notation "θ₀" => productAlmostHiggs S Y E
local notation "g₀" => productFiberMetric S hY hc
local notation "m₀" => trivialComoment S Y E

private theorem zeroGenerator (r : S) (b : ℂ) : realGenerator θ₀ 0 r b = 0 := by
  funext y
  have h : intrinsic θ₀ 0 y (Global.baseAxis r b y.1) = 0 := by
    change (2 : ℂ)⁻¹ • ((0 : (P).T10 y) - 0) = 0
    rw [sub_zero,smul_zero]
  change (realVertical P y (intrinsic θ₀ 0 y (Global.baseAxis r b y.1))).val = 0
  rw [h]
  rfl

theorem productGeometricData (x : S × Y) (h₀ : 0 ∈ O)
    (hs : (O : Set ℂ) ⊆ (baseDisk x.1).source) :
    ∃ d : GeometricData g₀ R θ₀ 0 m₀ x (diskBox E O) Y, d.Γ = 0 ∧ d.R = 0 := by
  let p := productDisks Y E x.1 h₀ hs
  let c := p.family
  have hz : 0 ∈ diskBox E O := ⟨h₀,Metric.mem_ball_self zero_lt_one⟩
  have hx : c.p x.2 0 = x := p.center x.2
  let A := Global.D A₀ A₀ (c.p x.2) 0
  let B := Global.D A₀ A₀ (c.p x.2).symm x
  have hA (v : A₀) : A (B v) = v := by
    have e := c.dp_dq hz x.2 v
    rw [hx] at e
    exact e
  have hB (v : A₀) : B (A v) = v := by
    have e := c.dq_dp hz x.2 v
    rw [hx] at e
    exact e
  obtain ⟨e,he⟩ := chart_frame x A B hA hB (p.first x.2) (p.hol x.2 _ hz)
  refine ⟨{
    charts := c
    covers := ?_
    i := x.2
    t := 0
    mem := hz
    point := hx
    frame := e
    vertical := he
    hol := ?_
    Γ := 0
    horizontal := ?_
    «R» := 0
    generator := ?_
    k := ⊥
    totallyReal := ?_
    belongs := ?_
    parallel := ?_
    member := ?_
    closed := ?_
    curvature := ?_
    equivariant := ?_
  },rfl,rfl⟩
  · intro y hy
    exact ⟨y.2,0,hz,(p.center _).trans (Prod.ext (Eq.symm hy) rfl)⟩
  · intro i t ht v
    exact (p.hol i t ht v).trans (product_inducedJ (c.p i t) _).symm
  · intro b i t ht
    exact p.horizontal i t ht b
  · intro b i t ht
    rw [zeroGenerator]
    exact map_zero (Global.D A₀ A₀ (c.p i) t)
  · intro Z hZ _ _ _ y _
    exact congrFun (show Z = 0 from hZ) y
  · intro b
    rw [zeroGenerator]
    exact Submodule.zero_mem _
  · intro b Z hZ
    rw [show Z = 0 from hZ,mlieBracket_zero_right]
    exact Submodule.zero_mem _
  · intro Z hZ
    rw [show Z = 0 from hZ]
    exact Submodule.zero_mem _
  · intro Z _ W hW
    rw [show W = 0 from hW,mlieBracket_zero_right]
    exact Submodule.zero_mem _
  · intro a b
    change Global.FiberComoment.along Prod.fst _ x.1 = 0
    funext y
    exact product_flat x.1 y.val (by
      rw [show y.val.1 = x.1 from y.property]
      exact mem_chart_source _ _) a b
  · intro Z hZ W hW
    have h : fiberValue («P» := P) m₀ Z x (by rw [show Z = 0 from hZ]; exact Submodule.zero_mem _) = 0 :=
      Subtype.ext (congrFun (show Z = 0 from hZ) x)
    rw [h,map_zero]
    rfl

end NonlinearBKNMorphism.Subexamples.MultiSection
