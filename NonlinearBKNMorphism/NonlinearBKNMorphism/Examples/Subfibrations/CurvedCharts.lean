import NonlinearBKNMorphism.Examples.Subfibrations.ChartFrame
import NonlinearBKNMorphism.Examples.Subfibrations.FiberDisk

/-!
# Product charts covering every point of a specified fiber

Translate the preferred base chart to its center and use a unit disk
in each fiber coordinate. This construction does not require the
preferred charts to have uniform size over the base.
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


variable {O : Opens ℂ}
variable (E) in
def diskBox (O : Opens ℂ) : Opens (ℂ × E) :=
  ⟨(O : Set ℂ) ×ˢ Metric.ball (0 : E) 1,O.isOpen.prod Metric.isOpen_ball⟩

local instance diskSelf : ChartedSpace (ℂ × E) (ℂ × E) := chartedSpaceSelf _

structure ProductDisks (s : S) (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace E Y] (O : Opens ℂ) where
  family : ChartFamily (ℂ × E) (S × Y) (diskBox E O) Y
  center : ∀ i, family.p i 0 = (s,i)
  first : ∀ i v, (Global.D A₀ A₀ (family.p i) 0 v).1 = v.1
  hol : ∀ i t, t ∈ diskBox E O → ∀ v : E,
    Global.D A₀ A₀ (family.p i) t (0,Complex.I • v) =
      Complex.I • Global.D A₀ A₀ (family.p i) t (0,v)
  horizontal : ∀ i t, t ∈ diskBox E O → ∀ b : ℂ,
    Global.D A₀ A₀ (family.p i) t (b,0) =
      (Global.baseAxis s (axisCoord s b) (family.p i t).1,0)

variable (Y E) in
def productDisks (s : S) (h₀ : 0 ∈ O) (hs : (O : Set ℂ) ⊆ (baseDisk s).source) :
    ProductDisks (E := E) s Y O := by
  choose d hd hm hf hi hh using fun y : Y => fiber_disk E y
  let p := fun i => (baseDisk s).prod (d i)
  let c : ChartFamily (ℂ × E) (S × Y) (diskBox E O) Y := {
    p := p
    mem := fun i _ h => ⟨hs h.1,hm i h.2⟩
    smooth := by
      intro i
      rw [modelWithCornersSelf_prod]
      have h := (baseDisk_forward s).prodMap (hf i)
      rw [chartedSpaceSelf_prod] at h
      exact h
    smooth_inv := by
      intro i
      rw [modelWithCornersSelf_prod]
      have h := (baseDisk_inverse s).prodMap (hi i)
      rw [chartedSpaceSelf_prod] at h
      exact h }
  have deriv (i : Y) (t : ℂ × E) (ht : t ∈ diskBox E O) :
      Global.D A₀ A₀ (c.p i) t =
       (Global.D ℂ ℂ (baseDisk s) t.1).prodMap (Global.D E E (d i) t.2) := by
    have h₁ := (baseDisk_forward s).contMDiffAt ((baseDisk s).open_source.mem_nhds (hs ht.1))
    have h₂ := (hf i).contMDiffAt ((d i).open_source.mem_nhds (hm i ht.2))
    unfold Global.D
    rw [modelWithCornersSelf_prod]
    have h := mfderiv_prodMap (p := t) (h₁.mdifferentiableAt (by simp))
      (h₂.mdifferentiableAt (by simp))
    rw [chartedSpaceSelf_prod] at h
    exact h
  refine ⟨c,fun i => Prod.ext (baseDisk_zero s) (hd i),?_,?_,?_⟩
  · intro i v
    have hz : 0 ∈ diskBox E O := ⟨h₀,Metric.mem_ball_self zero_lt_one⟩
    rw [deriv i 0 hz]
    change Global.D ℂ ℂ (baseDisk s) 0 v.1 = v.1
    rw [baseDisk_derivative _ _ (baseDisk_mem s),baseDisk_zero]
    exact GeometricData.center_axis s v.1
  · intro i t ht v
    have hdiff := (hf i).contMDiffAt ((d i).open_source.mem_nhds (hm i ht.2))
    have hl := (Suspension.complex_iff _ (hdiff.mdifferentiableAt (by simp))).mp
      (hh i _ (hm i ht.2)) v
    rw [deriv i t ht]
    refine Prod.ext ?_ hl
    change Global.D ℂ ℂ (baseDisk s) t.1 0 = Complex.I • Global.D ℂ ℂ (baseDisk s) t.1 0
    rw [map_zero,smul_zero]
  · intro i t ht b
    rw [deriv i t ht]
    exact Prod.ext (baseDisk_derivative s t.1 (hs ht.1) b) (map_zero (Global.D E E (d i) t.2))

end NonlinearBKNMorphism.Subexamples.MultiSection
