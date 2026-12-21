import NonlinearBKNMorphism.Geometry.HodgeVariation.CurveTensorPencil
import NonlinearBKNMorphism.Geometry.HodgeVariation.EulerSequence
import Mathlib.Tactic.LinearCombination
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
open DiskParametrix
set_option maxHeartbeats 2400000
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

namespace Pencil
variable {h : ComplexAtlas X} (P : Pencil h)

abbrev pair (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] (q : ℤ) :=
  ↥(forms X 0 q) × ↥(forms X 0 q)

def middle : pair X 0 →ₗ[ℂ] pair X 1 where
  toFun z := (delta h 0 z.1,delta h 0 z.2 - mult h 0 1 P.γ z.1)
  map_add' z u := by
    apply Prod.ext
    · exact map_add _ _ _
    · simp only [Prod.fst_add,Prod.snd_add,map_add]
      apply Subtype.ext
      funext x
      simp only [mult,Submodule.coe_sub,Submodule.coe_add,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
      ring
  map_smul' c z := by
    apply Prod.ext
    · exact map_smul _ _ _
    · simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply]
      apply Subtype.ext
      funext x
      simp only [mult,Submodule.coe_sub,Submodule.coe_smul_of_tower,Pi.mul_apply,
        Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      ring

def incl (q : ℤ) : ↥(forms X (-1) q) →ₗ[ℂ] pair X q where
  toFun z := (mult h 0 q P.firstForm z,mult h 0 q P.η z)
  map_add' z u := by
    apply Prod.ext <;> apply Subtype.ext <;> funext x <;>
      simp [mult,mul_add]
  map_smul' c z := by
    apply Prod.ext <;> apply Subtype.ext <;> funext x <;>
      simp [mult]

def proj (q : ℤ) : pair X q →ₗ[ℂ] ↥(forms X 1 q) where
  toFun z := mult h 1 q P.firstForm z.2 - mult h 1 q P.η z.1
  map_add' z u := by
    apply Subtype.ext
    funext x
    simp [mult]
    ring
  map_smul' c z := by
    apply Subtype.ext
    funext x
    simp [mult]
    ring

theorem inj (q : ℤ) : Function.Injective (P.incl q) := by
  intro a b e
  apply Subtype.ext
  funext x
  have h1 : P.firstForm.val x * a.val x = P.firstForm.val x * b.val x :=
    congrArg (fun z : pair X q => z.1.val x) e
  have h2 : P.η.val x * a.val x = P.η.val x * b.val x :=
    congrArg (fun z : pair X q => z.2.val x) e
  linear_combination P.α.val x * h1 + P.β.val x * h2 - (a.val x - b.val x) * P.split x

theorem surj (q : ℤ) : Function.Surjective (P.proj q) := by
  intro a
  refine ⟨(-mult h 0 q P.β a,mult h 0 q P.α a),Subtype.ext ?_⟩
  funext x
  change P.firstForm.val x * (P.α.val x * a.val x) - P.η.val x * (-(P.β.val x * a.val x)) = a.val x
  linear_combination a.val x * P.split x

theorem exact_row (q : ℤ) : Function.Exact (P.incl q) (P.proj q) := by
  intro z
  constructor
  · intro hz
    have he (x : X) : P.firstForm.val x * z.2.val x - P.η.val x * z.1.val x = 0 :=
      congrArg (fun a : ↥(forms X 1 q) => a.val x) hz
    refine ⟨mult h (-1) q P.α z.1 + mult h (-1) q P.β z.2,?_⟩
    apply Prod.ext <;> apply Subtype.ext <;> funext x
    · change P.firstForm.val x * (P.α.val x * z.1.val x + P.β.val x * z.2.val x) = z.1.val x
      linear_combination z.1.val x * P.split x + P.β.val x * he x
    · change P.η.val x * (P.α.val x * z.1.val x + P.β.val x * z.2.val x) = z.2.val x
      linear_combination z.2.val x * P.split x - P.α.val x * he x
  · rintro ⟨a,rfl⟩
    apply Subtype.ext
    funext x
    change P.firstForm.val x * (P.η.val x * a.val x) - P.η.val x * (P.firstForm.val x * a.val x) = 0
    ring

theorem left :
    (P.incl 1).comp (delta h (-1)) = P.middle.comp (P.incl 0) := by
  apply LinearMap.ext
  intro z
  apply Prod.ext <;> apply Subtype.ext <;> funext x
  · change P.firstForm.val x * (delta h (-1) z).val x = (delta h 0 (mult h 0 0 P.firstForm z)).val x
    rw [delta_mul,P.hol]
    simp
  · change P.η.val x * (delta h (-1) z).val x =
      (delta h 0 (mult h 0 0 P.η z)).val x - P.γ.val x * (P.firstForm.val x * z.val x)
    rw [delta_mul,P.lift]
    ring

theorem right :
    (P.proj 1).comp P.middle = (delta h 1).comp (P.proj 0) := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  funext x
  change P.firstForm.val x * ((delta h 0 z.2).val x - P.γ.val x * z.1.val x) -
    P.η.val x * (delta h 0 z.1).val x =
      (delta h 1 (mult h 1 0 P.firstForm z.2 - mult h 1 0 P.η z.1)).val x
  rw [map_sub,Submodule.coe_sub,Pi.sub_apply,delta_mul,delta_mul,P.lift,P.hol]
  simp
  ring

open Module
include P in
theorem euler_rel
    [FiniteDimensional ℂ ↥(delta h (-1)).ker] [FiniteDimensional ℂ ↥(delta h 1).ker]
    [FiniteDimensional ℂ (Coker (delta h (-1)))] [FiniteDimensional ℂ (Coker (delta h 1))]
    [FiniteDimensional ℂ ↥(delta h 0).ker] [FiniteDimensional ℂ (Coker (delta h 0))] :
    finrank ℂ ↥(delta h (-1)).ker + finrank ℂ ↥(delta h 1).ker +
      2 * finrank ℂ (Coker (delta h 0)) =
    finrank ℂ (Coker (delta h (-1))) + finrank ℂ (Coker (delta h 1)) +
      2 * finrank ℂ ↥(delta h 0).ker := by
  have e := euler_add (delta h (-1)) P.middle (delta h 1)
    (P.incl 0) (P.proj 0) (P.incl 1) (P.proj 1)
    (P.inj 0) (P.surj 0) (P.inj 1) (P.surj 1)
    (P.exact_row 0) (P.exact_row 1) P.left P.right
  let I := fun q : ℤ => LinearMap.inr ℂ ↥(forms X 0 q) ↥(forms X 0 q)
  let J := fun q : ℤ => LinearMap.fst ℂ ↥(forms X 0 q) ↥(forms X 0 q)
  have hi (q : ℤ) : Function.Injective (I q) := fun _ _ e => congrArg Prod.snd e
  have hj (q : ℤ) : Function.Surjective (J q) := fun a => ⟨(a,0),rfl⟩
  have hs (q : ℤ) : Function.Exact (I q) (J q) := by
    rintro ⟨a,b⟩
    constructor
    · intro he
      exact ⟨b,Prod.ext he.symm rfl⟩
    · rintro ⟨a,ha⟩
      exact (congrArg Prod.fst ha).symm
  have hl : (I 1).comp (delta h 0) = P.middle.comp (I 0) := by
    apply LinearMap.ext
    intro z
    change (0,_) = (delta h 0 0,delta h 0 z - mult h 0 1 P.γ 0)
    rw [map_zero,show mult h 0 1 P.γ (0 : ↥(forms X 0 0)) = 0 from
      Subtype.ext (mul_zero P.γ.val),sub_zero]
    rfl
  have e' := euler_add (delta h 0) P.middle (delta h 0) (I 0) (J 0) (I 1) (J 1)
    (hi 0) (hj 0) (hi 1) (hj 1) (hs 0) (hs 1) hl rfl
  omega

end Pencil

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
end
