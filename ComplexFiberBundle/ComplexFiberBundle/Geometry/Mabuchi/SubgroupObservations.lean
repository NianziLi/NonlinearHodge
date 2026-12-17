import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedMeasurement
import ComplexFiberBundle.Geometry.KahlerFibrations.LiftableSamples
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
namespace ComplexFiberBundle.Geometry.Mabuchi.Albanese
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] {H : Subgroup (Bihol n Y)}

local notation "Z" => Coord n

open ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent
open private chooseTests from ComplexFiberBundle.Geometry.AssociatedBundles.FiniteEvaluationsForVerticalFields

section Samples
variable [CompactSpace Y]

/-- Finite scalar observations chosen on the given subspace of fields.
The second conclusion gives the dual basis used to move the observations. -/
theorem subgroupSamples (S : Submodule ℂ (holFields Z Y)) :
    ∃ (d : ℕ) (x : Fin d → Y) (l : Fin d → Z →L[ℂ] ℂ)
        (W : Fin d → holFields Z Y),
      (∀ V : holFields Z Y, V ∈ S → (∀ i, l i (V.val (x i)) = 0) → V = 0) ∧
      (∀ i, W i ∈ S) ∧
      ∀ (v : Fin d → ℂ) (i), l i (∑ k, v k • (W k).val (x i)) = v i := by
  have h : ComplexAtlas Z Y := by
    intro a b x ha hb
    have h₁ : ContMDiffAt 𝓘(ℂ,Z) 𝓘(ℂ,Z) ∞ (chartAt Z a).symm (chartAt Z a x) :=
      contMDiffOn_chart_symm.contMDiffAt
        ((chartAt Z a).open_target.mem_nhds ((chartAt Z a).map_source ha))
    have h₂ : ContMDiffAt 𝓘(ℂ,Z) 𝓘(ℂ,Z) ∞ (chartAt Z b)
        ((chartAt Z a).symm (chartAt Z a x)) := by
      rw [(chartAt Z a).left_inv ha]
      exact contMDiffOn_chart.contMDiffAt ((chartAt Z b).open_source.mem_nhds hb)
    exact contMDiffAt_iff_contDiffAt.mp (h₂.comp _ h₁)
  let : FiniteDimensional ℂ (holFields Z Y) := (finiteHolomorphicTangent h).1
  let V := S
  let D : (Y × (Z →L[ℂ] ℂ)) → Module.Dual ℂ V := fun q =>
    q.2.toLinearMap.comp ((LinearMap.proj q.1).comp (((holFields Z Y).subtype).comp V.subtype))
  have sep (v : V) (hv : ∀ q, D q v = 0) : v = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    funext y
    change v.val.val y = 0
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro l
    exact hv (y,LinearMap.toContinuousLinearMap l)
  obtain ⟨m,t,ht⟩ := chooseTests (Module.finrank ℂ V) V le_rfl D sep
  let f : V →ₗ[ℂ] (Fin m → ℂ) := LinearMap.pi (fun i => D (t i))
  let e := LinearEquiv.ofBijective f ht
  let w := fun i => e.symm (Pi.basisFun ℂ (Fin m) i)
  refine ⟨m,fun i => (t i).1,fun i => (t i).2,fun i => (w i).val,?_,
    fun i => (w i).property,?_⟩
  · intro A hA eq
    have hA' : A ∈ V := hA
    have hn : (⟨A,hA'⟩ : V) = 0 := by
      apply e.injective
      rw [map_zero]
      exact funext eq
    exact congrArg Subtype.val hn
  · intro v i
    have he (a : Fin m) : (t i).2 ((w a).val.val (t i).1) =
        (Pi.basisFun ℂ (Fin m) a) i := congrFun (e.apply_symm_apply _) i
    rw [map_sum]
    simp only [map_smul,he]
    have hq := congrFun ((Pi.basisFun ℂ (Fin m)).sum_repr v) i
    simpa only [Pi.basisFun_repr,Finset.sum_apply,Pi.smul_apply] using hq

end Samples

namespace SubgroupCoordinates

variable {d : ℕ}

def obs (x : Fin d → Y) (g : H) (i : Fin d) : Z :=
  chartAt Z (x i) (g.val.e (x i))

def readSamples (x : Fin d → Y) (l : Fin d → Coord n →L[ℂ] ℂ)
    (F : (Fin d → ℂ) → H)
    (p : (Fin d → Z) × (Fin d → ℂ)) (i : Fin d) :=
  l i (chartAt Z (x i) ((F p.2).val.e ((chartAt Z (x i)).symm (p.1 i))) - origin Z (x i))

def RegularMotion (F : (Fin d → ℂ) → H) : Prop :=
  ∀ᶠ p in 𝓝 (0:Fin d → ℂ), ∀ y,
    MDifferentiableAt ((𝓘(ℂ,Fin d → ℂ)).prod 𝓘(ℂ,Z)) 𝓘(ℂ,Z)
      (fun q => (F q.1).val.e q.2) (p,y)

variable (x : Fin d → Y) (l : Fin d → Coord n →L[ℂ] ℂ)
    {F : (Fin d → ℂ) → H}
omit [IsManifold 𝓘(ℂ,Z) ⊤ Y] in
theorem observe_one (i : Fin d) : obs x (1:H) i = origin Z (x i) := rfl

/-- The holomorphic observation problem depends only on the underlying
automorphisms. Apply the implicit function construction to the tautological
lifts on the trivial line. -/
theorem parameters (h₀ : F 0 = 1) (hF : RegularMotion F)
    (hD : ∀ (v : Fin d → ℂ) (i),
      l i (fderiv ℂ (fun p => chartAt Z (x i) ((F p).val.e (x i))) 0 v) = v i) :
    ∃ r : (Fin d → Z) → (Fin d → ℂ), r (obs x (1:H)) = 0 ∧
      (∀ᶠ z in 𝓝 (obs x (1:H)), DifferentiableAt ℂ r z ∧ readSamples x l F (z,r z) = 0) ∧
      ∀ᶠ p in 𝓝 (obs x (1:H),(0:Fin d → ℂ)), readSamples x l F p = 0 → r p.1 = p.2 := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let L : LineAtlas n Y Unit :=
    { U := fun _ => univ
      isOpen := fun _ => isOpen_univ
      cover := fun _ => ⟨(),mem_univ _⟩
      τ := fun _ _ _ => 1
      nonzero := fun _ _ _ _ _ => one_ne_zero
      cocycle := fun _ _ _ _ _ _ _ => one_mul _
      hol := fun _ _ _ _ _ _ _ => contDiffAt_const }
  have h (g : Bihol n Y) : g ∈ polarizedGroup L :=
    ⟨fun _ _ _ => 1,fun _ _ _ _ _ => one_ne_zero,
      fun _ _ _ _ _ _ _ => contDiffAt_const,fun _ _ _ _ _ _ _ _ _ => rfl⟩
  let G : (Fin d → ℂ) → polarizedGroup L := fun p => ⟨(F p).val,h _⟩
  have hG : G 0 = 1 := by
    apply Subtype.ext
    change (F 0).val = (1 : H).val
    rw [h₀]
  have hr : LieCoordinates.RegularMotion G := by
    filter_upwards [hF] with p hp
    intro y
    exact hp y
  have hd (v : Fin d → ℂ) (i) :
      l i (fderiv ℂ (fun p => chartAt Z (x i) ((G p).val.e (x i))) 0 v) = v i := by
    change l i (fderiv ℂ (fun p => chartAt Z (x i) ((F p).val.e (x i))) 0 v) = v i
    exact hD v i
  have ho : LieCoordinates.obs x (1 : polarizedGroup L) = obs x (1 : H) := by
    funext i
    rfl
  have hs : LieCoordinates.readSamples x l G = readSamples x l F := by
    funext p i
    rfl
  have ht := LieCoordinates.parameters x l hG hr hd
  rw [ho,hs] at ht
  exact ht

end SubgroupCoordinates
end ComplexFiberBundle.Geometry.Mabuchi.Albanese
end
