import ComplexFiberBundle.Geometry.PeriodMaps.FlatLineMonodromy
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodExponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open scoped Manifold ContDiff Topology unitInterval
open Filter
universe u v w
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S]


open NonlinearHodge.PaperGeometry.PeriodCoordinates

def value (u : UnitsA) : ℂ := u.toMul.val

theorem value_ne (u : UnitsA) : value u ≠ 0 := u.toMul.ne_zero

theorem value_injective : Function.Injective value := by
  intro u v h
  exact congrArg Additive.ofMul (show u.toMul = v.toMul from Units.ext h)

def turn : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem turn_ne : turn ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

def expUnit : ℂ →+ UnitsA where
  toFun z := Additive.ofMul (Units.mk0 (periodExp z) (Complex.exp_ne_zero _))
  map_zero' := by
    apply value_injective
    change Complex.exp (turn * 0) = 1
    simp
  map_add' z w := by
    apply value_injective
    change Complex.exp (turn * (z+w)) = Complex.exp (turn*z) * Complex.exp (turn*w)
    rw [mul_add,Complex.exp_add]

def exponential (v : Periods X) : Char X := expUnit.comp v

theorem exp_eval (v : Periods X) (z : IntegralH1 X) :
    value (exponential v z) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * v z) := rfl

def integral (m : Lattice X) : Periods X where
  toFun z := (m z : ℂ)
  map_zero' := by simp
  map_add' := by simp

theorem same_character (v w : Periods X) :
    exponential v = exponential w ↔ ∃ m : Lattice X, v = w + integral m := by
  constructor
  · intro h
    have hm (x : IntegralH1 X) : ∃ n : ℤ, v x = w x + n :=
      (periodExp_eq_iff _ _).mp (congrArg value (DFunLike.congr_fun h x))
    choose m e using hm
    have he (x : IntegralH1 X) : (m x : ℂ) = v x - w x := by rw [e]; abel
    let k : Lattice X := {
      toFun := m
      map_zero' := by
        have hz := he 0
        simp at hz
        exact hz
      map_add' := by
        intro x y
        have ha : (m (x+y) : ℂ) = (m x : ℂ) + (m y : ℂ) := by
          rw [he,he,he,map_add,map_add]
          abel
        exact_mod_cast ha }
    exact ⟨k,AddMonoidHom.ext e⟩
  · rintro ⟨m,rfl⟩
    apply AddMonoidHom.ext
    intro x
    apply value_injective
    exact (periodExp_eq_iff _ _).mpr ⟨m x,rfl⟩

def translationSetoid (X : Type u) [TopologicalSpace X] : Setoid (Periods X) where
  r v w := ∃ m : Lattice X, v = w + integral m
  iseqv := by
    simp_rw [← same_character]
    exact ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

abbrev Torus (X : Type u) [TopologicalSpace X] := Quotient (translationSetoid X)
def reduce (v : Periods X) : Torus X := Quotient.mk _ v

def torusCharacter : Torus X → Char X :=
  Quotient.lift exponential (fun v w h => (same_character v w).mpr h)

theorem torusCharacter_inj : Function.Injective (torusCharacter (X:=X)) := by
  intro v w
  induction v using Quotient.inductionOn with | h v =>
  induction w using Quotient.inductionOn with | h w =>
  exact fun h => Quotient.sound ((same_character v w).mp h)

structure Mark (X : Type u) [TopologicalSpace X] where
  rank : ℕ
  coords : IntegralH1 X ≃+ (Fin rank → ℤ)

namespace Mark
variable (b : Mark X)

def gen (i : Fin b.rank) : IntegralH1 X := b.coords.symm (flag i)

theorem expansion (z : IntegralH1 X) : z = ∑ i, (b.coords z i) • b.gen i := by
  apply b.coords.injective
  rw [map_sum]
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp [gen]
  · intro j _ hj
    simp [gen,flag_miss (Ne.symm hj)]
  · simp

theorem agree {G : Type w} [AddCommGroup G] {f g : IntegralH1 X →+ G}
    (he : ∀ i, f (b.gen i) = g (b.gen i)) : f = g := by
  apply AddMonoidHom.ext
  intro z
  rw [b.expansion z,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul,map_zsmul,he]

def combine (v : Fin b.rank → ℂ) : Periods X where
  toFun x := ∑ i, (b.coords x i : ℂ) * v i
  map_zero' := by simp
  map_add' := by intro x y; simp [add_mul,Finset.sum_add_distrib]

theorem combine_gen (v : Fin b.rank → ℂ) (i : Fin b.rank) : b.combine v (b.gen i) = v i := by
  change ∑ j, (b.coords (b.gen i) j : ℂ) * v j = v i
  rw [Finset.sum_eq_single i]
  · simp [gen]
  · intro j _ hj
    simp [gen,flag_miss hj]
  · simp

def localLog (u v : UnitsA) : ℂ :=
  (Complex.log (value u) + Complex.log (value v / value u)) / turn

theorem exp_localLog (u v : UnitsA) : expUnit (localLog u v) = v := by
  apply value_injective
  change Complex.exp (turn * ((Complex.log (value u) +
    Complex.log (value v / value u)) / turn)) = _
  rw [mul_div_cancel₀ _ turn_ne,Complex.exp_add,Complex.exp_log (value_ne _),
    Complex.exp_log (div_ne_zero (value_ne _) (value_ne _)),mul_div_cancel₀ _ (value_ne _)]

def lift (u v : Char X) : Periods X := b.combine (fun i =>
  localLog (u (b.gen i)) (v (b.gen i)))

theorem exp_lift (u v : Char X) : exponential (b.lift u v) = v := by
  apply b.agree
  intro i
  unfold exponential lift
  rw [AddMonoidHom.comp_apply,combine_gen,exp_localLog]

def chartEquiv : Torus X ≃ Char X :=
  Equiv.ofBijective torusCharacter ⟨torusCharacter_inj,
    fun χ => ⟨reduce (b.lift χ χ), b.exp_lift χ χ⟩⟩

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem log_holomorphic (v : E → UnitsA) (x : E)
    (h : DifferentiableAt ℂ (fun y => value (v y)) x) :
    DifferentiableAt ℂ (fun y => localLog (v x) (v y)) x := by
  have hh : DifferentiableAt ℂ (fun y => value (v y) / value (v x)) x := by
    simp only [div_eq_mul_inv]
    exact h.mul_const _
  have hz : (fun y => value (v y) / value (v x)) x ∈ Complex.slitPlane := by
    simpa only [div_self (value_ne _)] using (show (1 : ℂ) ∈ Complex.slitPlane from
      Complex.one_mem_slitPlane)
  unfold localLog
  simp only [div_eq_mul_inv] at hh hz ⊢
  exact ((hh.clog hz).const_add _).mul_const _

theorem holomorphic_lift (χ : E → Char X) (x : E)
    (h : ∀ z, DifferentiableAt ℂ (fun y => value (χ y z)) x) (z : IntegralH1 X) :
    DifferentiableAt ℂ (fun y => b.lift (χ x) (χ y) z) x := by
  change DifferentiableAt ℂ (fun y => ∑ i, (b.coords z i : ℂ) *
    localLog (χ x (b.gen i)) (χ y (b.gen i))) x
  exact DifferentiableAt.fun_sum fun i _ =>
    (log_holomorphic (fun y => χ y (b.gen i)) x (h _)).const_mul _

end Mark

end

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
