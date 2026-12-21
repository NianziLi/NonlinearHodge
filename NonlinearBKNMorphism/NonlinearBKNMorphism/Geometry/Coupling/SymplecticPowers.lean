import NonlinearBKNMorphism.Geometry.Coupling.SymplecticSlice
import NonlinearBKNMorphism.Cohomology.Transgression.HorizontalPower
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorPowerPlots
import Batteries.Tactic.OpenPrivate

/-!
# The two exterior powers in the normalized horizontal correction

Both numerators are evaluated on two horizontal lifts and an ordered
family of vertical vectors. The ratios are independent of that family
when the vertical top form does not vanish on it.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global.SymplecticSlice

open Bochner Graphs.Hamiltonian MeasureTheory
open scoped Manifold ContDiff

open private pull_mul_lifted from NonlinearBKNMorphism.Cohomology.Transgression.PowerProjection

variable {B V X S Y : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {f : X → S} {s : S} {W : Subfibrations.TwoForm (B × V) X}
    (F : SymplecticSlice V Y f s W) (Ω : Subfibrations.TwoForm (B × V) X)
    (L : X → B →L[ℝ] (B × V))

local notation "E" => B × V

def blockValue (u v : B) (y : Y) : ℝ := val Ω (F.incl y) ![L (F.incl y) u,L (F.incl y) v]

def mixedRatio {n : ℕ} (u v : B) (y : Y) (w : Fin (2*n) → V) : ℝ :=
  let x := F.incl y
  let ζ := (val Ω x).compContinuousLinearMap (L x)
  let Z := ζ.compContinuousLinearMap (D E B f x)
  wedgeEval (Fin.cons (L x u) (Fin.cons (L x v) (D V E F.incl y ∘ w)))
    (degreeTwo Z * degreeTwo (val Ω x) ^ n) / exteriorPower n (val F.omega y) w

def powerRatio {n : ℕ} (u v : B) (y : Y) (w : Fin (2*n) → V) : ℝ :=
  let x := F.incl y
  exteriorPower (n+1) (val Ω x)
    (Fin.cons (L x u) (Fin.cons (L x v) (D V E F.incl y ∘ w))) /
      exteriorPower n (val F.omega y) w

variable (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (he : ∀ x a b, D (B × V) B f x a = 0 → D (B × V) B f x b = 0 →
      val Ω x ![a,b] = val W x ![a,b])
    (hr : ∀ x u, D (B × V) B f x (L x u) = u)
    (ho : ∀ x u z, D (B × V) B f x z = 0 → val Ω x ![L x u,z] = 0)

include hf he in
theorem vertical_top {n : ℕ} (y : Y) (w : Fin (2*n) → V) :
    exteriorPower n (val F.omega y) w =
      exteriorPower n (val Ω (F.incl y)) (D V E F.incl y ∘ w) := by
  have e : val F.omega y =
      (val Ω (F.incl y)).compContinuousLinearMap (D V E F.incl y) := by
    apply two_ext
    intro a b
    rw [omega,val_pull,eval_comp]
    exact (he _ _ _ (F.vertical hf y a) (F.vertical hf y b)).symm
  rw [e,exteriorPower_comp,ContinuousAlternatingMap.compContinuousLinearMap_apply]

include hf he hr in
theorem mixedRatio_eq {n : ℕ} (u v : B) (y : Y) (w : Fin (2*n) → V)
    (hw : exteriorPower n (val F.omega y) w ≠ 0) :
    F.mixedRatio Ω L u v y w = F.blockValue Ω L u v y := by
  let x := F.incl y
  have hv (i : Fin (2*n)) : D E B f x ((D V E F.incl y ∘ w) i) = 0 := F.vertical hf y _
  apply (div_eq_iff hw).mpr
  rw [pull_mul_lifted _ _ _ hv, hr,hr,F.vertical_top Ω hf he,
    exteriorPower_apply,eval_comp]
  rfl

include hf he hr ho in
theorem powerRatio_eq {n : ℕ} (hd : 2*n = Module.finrank ℝ V)
    (u v : B) (y : Y) (w : Fin (2*n) → V)
    (hw : exteriorPower n (val F.omega y) w ≠ 0) :
    F.powerRatio Ω L u v y w = ((n : ℝ) + 1) * F.blockValue Ω L u v y := by
  let x := F.incl y
  have hv (i : Fin (2*n)) : D E B f x ((D V E F.incl y ∘ w) i) = 0 := F.vertical hf y _
  have hk : Module.finrank ℝ (LinearMap.ker (D E B f x).toLinearMap) = 2*n := by
    let p := (D E B f x).toLinearMap
    have hp : Function.Surjective p := fun b => ⟨_,hr x b⟩
    have e := p.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hp,finrank_top,Module.finrank_prod] at e
    exact (Nat.add_left_cancel e).trans hd.symm
  apply (div_eq_iff hw).mpr
  rw [horizontal_power _ (D E B f x) (L x) (hr x) (ho x) hk _ hv,
    hr,hr,F.vertical_top Ω hf he]
  rfl

end NonlinearBKNMorphism.Coupling.Global.SymplecticSlice
