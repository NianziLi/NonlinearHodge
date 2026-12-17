import ComplexFiberBundle.Geometry.PeriodMaps.RelativeHodgeKernel
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- Holomorphic line bundle coefficients written additively, so that tensoring
is the group operation in the same resolution as the structure sheaf. -/
abbrev UnitValue := Additive ℂˣ

def uval (z : UnitValue) : ℂ := z.toMul.val

theorem uval_ne (z : UnitValue) : uval z ≠ 0 := z.toMul.ne_zero

theorem uval_inj : Function.Injective uval :=
  fun z w h => congrArg Additive.ofMul (Units.ext (show z.toMul.val = w.toMul.val from h))

@[simp] theorem uval_zero : uval 0 = 1 := rfl

@[simp] theorem uval_add (z w : UnitValue) : uval (z+w) = uval z * uval w := rfl

def tau : ℂ := 2 * (Real.pi : ℂ) * Complex.I
theorem tau_ne : tau ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

def expUnit : ℂ →+ UnitValue where
  toFun z := Additive.ofMul (Units.mk0 (z * tau).exp (Complex.exp_ne_zero _))
  map_zero' := by
    apply uval_inj
    change Complex.exp (0 * tau) = 1
    rw [zero_mul, Complex.exp_zero]
  map_add' z w := by
    apply uval_inj
    change Complex.exp ((z + w) * tau) = Complex.exp (z * tau) * Complex.exp (w * tau)
    rw [add_mul, Complex.exp_add]

@[simp] theorem uval_exp (z : ℂ) : uval (expUnit z) = (z * tau).exp := rfl

def ulog (z : UnitValue) := (uval z).log / tau

@[simp] theorem exp_ulog (z : UnitValue) : expUnit (ulog z) = z := by
  apply uval_inj
  rw [uval_exp, ulog, div_mul_cancel₀ _ tau_ne, Complex.exp_log (uval_ne z)]

theorem expUnit_eq_zero_iff (z : ℂ) : expUnit z = 0 ↔ ∃ n : ℤ, z = ↑n := by
  rw [← uval_inj.eq_iff, uval_zero, uval_exp, Complex.exp_eq_one_iff]
  exact exists_congr fun n => mul_left_inj' tau_ne

@[simp] theorem expUnit_int (n : ℤ) : expUnit n = 0 :=
  (expUnit_eq_zero_iff _).mpr ⟨n,rfl⟩

variable (D : Type) [NormedAddCommGroup D] [NormedSpace ℂ D]
  (X : Type) [TopologicalSpace X] [ChartedSpace D X]

/-- Multiplicative holomorphic germs. The next lemma identifies the image
presentation with the intrinsic holomorphic-unit condition. -/
def unitCoeff : Cech.Coeff X UnitValue :=
  fun x => (oxCoeff D X x).map (act id expUnit)

theorem expCoeff : MapsCoeff (oxCoeff D X) (unitCoeff D X) expUnit :=
  fun _ u hu => ⟨u, hu, rfl⟩

variable {X}


theorem expUnit_eq_iff (z w : ℂ) : expUnit z = expUnit w ↔ ∃ n : ℤ, z - w = ↑n := by
  rw [← expUnit_eq_zero_iff, map_sub, sub_eq_zero]

theorem expUnit_contMDiff {x : X} {u : X → ℂ}
    (hu : ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ u x) :
    ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ (uval ∘ expUnit ∘ u) x :=
  (Complex.contDiff_exp (𝕜 := ℂ)).contDiffAt.contMDiffAt.comp x
    (hu.mul (contMDiffAt_const (c := tau)))

theorem int_ox_const {x : X} (u : X → ℤ)
    (h : (fun z => (u z : ℂ)) ∈ oxCoeff D X x) : ∀ᶠ z in 𝓝 x, u z = u x := by
  change ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ (fun z => (u z : ℂ)) z at h
  have hc : ContinuousAt u x :=
    Complex.isClosedEmbedding_intCast.isInducing.continuousAt_iff.mpr
      h.self_of_nhds.continuousAt
  exact hc.eventually (isOpen_discrete ({u x} : Set ℤ) |>.eventually_mem (Set.mem_singleton _))

theorem unitCoeff_iff (x : X) (u : X → UnitValue) :
    u ∈ unitCoeff D X x ↔ uval ∘ u ∈ oxCoeff D X x := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    change ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ v z at hv
    rw [show uval ∘ (act id expUnit v) = uval ∘ expUnit ∘ v from rfl]
    exact hv.mono fun _ hz => expUnit_contMDiff D hz
  · intro hu
    change ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ (uval ∘ u) z at hu
    let v (z : X) := uval (u z) * (uval (u x))⁻¹
    have hv : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ v z :=
      hu.mono fun z hz => hz.mul (contMDiffAt_const (c := (uval (u x))⁻¹))
    have hs : ∀ᶠ z in 𝓝 x, v z ∈ Complex.slitPlane := by
      apply hv.self_of_nhds.continuousAt.eventually
      apply Complex.isOpen_slitPlane.eventually_mem
      rw [show v x = 1 from mul_inv_cancel₀ (uval_ne _)]
      exact Complex.one_mem_slitPlane
    refine ⟨fun z => (v z).log / tau + ulog (u x), ?_, ?_⟩
    · change ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤
        (fun z => (v z).log / tau + ulog (u x)) z
      filter_upwards [hv,hs] with z hz hs'
      simp only [div_eq_mul_inv]
      exact (((Complex.contDiffAt_log hs').contMDiffAt.comp z hz).mul
        (contMDiffAt_const (c := tau⁻¹))).add (contMDiffAt_const (c := ulog (u x)))
    · funext z
      change expUnit ((v z).log / tau + ulog (u x)) = u z
      apply uval_inj
      have hn : v z ≠ 0 := mul_ne_zero (uval_ne _) (inv_ne_zero (uval_ne _))
      rw [map_add, exp_ulog, uval_add, uval_exp, div_mul_cancel₀ _ tau_ne,
        Complex.exp_log hn]
      exact inv_mul_cancel_right₀ (uval_ne (u x)) (uval (u z))

theorem unitSections_iff (U : Opens X) (u : X → UnitValue) :
    (∀ x ∈ U, u ∈ unitCoeff D X x) ↔
    ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ (uval ∘ u) U := by
  simp only [unitCoeff_iff, oxSections_iff]

theorem unitCoeff_pull (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {Y : Type} [TopologicalSpace Y] [ChartedSpace Z Y] {e : Y → X}
    (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e) :
    PullsCoeff (unitCoeff D X) (unitCoeff Z Y) e (AddMonoidHom.id UnitValue) := by
  intro y u hu
  apply (unitCoeff_iff Z _ _).mpr
  exact PullSquare.ox D Z he y _ ((unitCoeff_iff D _ _).mp hu)

theorem expSections_pull {S Y T : Type} [TopologicalSpace S] [TopologicalSpace Y]
    [TopologicalSpace T] {f : X → S} {h : Y → T} {e : Y → X} {g : T → S}
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℂ Z] [ChartedSpace Z Y]
    (q : PullSquare f h e g) (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e)
    (V : Opens S) (u : continuousSections q.hf (oxCoeff D X) V) :
    q.pullSections (unitCoeff_pull D Z he) V ((expCoeff D X).mapSections q.hf V u) =
      (expCoeff Z Y).mapSections q.hh _
        (q.pullSections (PullSquare.ox D Z he) V u) :=
  q.mapSections_pull (PullSquare.ox D Z he) (unitCoeff_pull D Z he) (expCoeff D X) (expCoeff Z Y) (fun _ => rfl) V u

variable {S : Type} [TopologicalSpace S] {f : X → S} (hf : Continuous f)
  {U : Opens X}

def intFun : (X → ℤ) →+ (X → ℂ) := act id (Int.castRingHom ℂ).toAddMonoidHom

def expFun : (X → ℂ) →+ (X → UnitValue) := act id expUnit

omit [TopologicalSpace X] in
lemma expFun_int (n : X → ℤ) : expFun (intFun n) = 0 := by
  funext z
  exact expUnit_int _

omit [TopologicalSpace X] in
lemma expFun_surj (v : X → UnitValue) : ∃ w : X → ℂ, expFun w = v :=
  ⟨ulog ∘ v, funext fun z => exp_ulog (v z)⟩

/-- A function with holomorphic exponential differs from a holomorphic
function by an arbitrary integer-valued function. This is a statement on
representatives before any quotient. -/
theorem local_integer_difference {x : X} (v : X → ℂ)
    (h : expFun v ∈ unitCoeff D X x) : ∃ n : X → ℤ, v - intFun n ∈ oxCoeff D X x := by
  obtain ⟨u,hu,e⟩ := h
  have hh (z : X) : ∃ m : ℤ, v z - u z = ↑m :=
    (expUnit_eq_iff _ _).mp (congrFun e.symm z)
  choose n hn using hh
  refine ⟨n,?_⟩
  rw [show intFun n = v - u from funext fun z => (hn z).symm, sub_sub_cancel]
  exact hu

/-- A holomorphic cocycle whose exponential is a coboundary is integral.
The local integer corrections are shown to be a code by subtracting
the integer correction of a common lift over a neighborhood. -/
theorem expCode_kernel (p : Code (oxCoeff D X) U)
    (h : clQ (unrestricted (unitCoeff D X) U 0) = clQ ((expCoeff D X).mapCode p)) :
    ∃ n : Code (invCoeff f integerGerms integerCoordinates) U,
      clQ ((integerToOx D hf).mapCode n) = clQ p := by
  obtain ⟨b,hb⟩ := (zero_iff_global_lift _).mp h
  obtain ⟨v,rfl⟩ := expFun_surj b
  have hu (x : X) (hx : x ∈ U) : expFun (p.rep x - v) ∈ unitCoeff D X x := by
    rw [map_sub]
    exact hb x hx
  choose! n hn using fun x (hx : x ∈ U) => local_integer_difference D _ (hu x hx)
  have hl (x : X) (hx : x ∈ U) :
      ∃ w : X → ℤ, ∀ᶠ y in 𝓝 x, n y - w ∈ invCoeff f integerGerms integerCoordinates y := by
    obtain ⟨a,ha⟩ := p.lift x hx
    have he : expFun (a - v) ∈ unitCoeff D X x := by
      rw [show a - v = (p.rep x - v) - (p.rep x - a) by abel, map_sub]
      exact (unitCoeff D X x).sub_mem (hu x hx) (expCoeff D X x _ ha.self_of_nhds)
    obtain ⟨w,hw⟩ := local_integer_difference D (a-v) he
    have hnear : ∀ᶠ y in 𝓝 x, a - v - intFun w ∈ oxCoeff D X y :=
      near_twice (R := fun y => ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ (a - v - intFun w) y) hw
    refine ⟨w,?_⟩
    filter_upwards [ha,hnear,U.isOpen.eventually_mem hx] with y hy hy' hyU
    apply (invCoeff_integer_iff hf y _).mpr
    refine ⟨(n y - w) y,int_ox_const D (n y - w) ?_⟩
    change intFun (n y - w) ∈ oxCoeff D X y
    rw [map_sub, show intFun (n y) - intFun w =
        (p.rep y - a) + (a - v - intFun w) - (p.rep y - v - intFun (n y)) by abel]
    exact (oxCoeff D X y).sub_mem ((oxCoeff D X y).add_mem hy hy') (hn y hyU)
  refine ⟨⟨n,hl⟩,Quot.sound ⟨v,?_⟩⟩
  intro x hx
  change p.rep x - intFun (n x) - v ∈ oxCoeff D X x
  rw [sub_right_comm]
  exact hn x hx

theorem expHOne_integer (U : Opens X)
    (n : HOne (invCoeff f integerGerms integerCoordinates) U) :
    (expCoeff D X).mapHOne U ((integerToOx D hf).mapHOne U n) =
      clQ (unrestricted (unitCoeff D X) U 0) := by
  refine Quot.inductionOn n ?_
  intro p
  symm
  apply (zero_iff_global_lift ((expCoeff D X).mapCode ((integerToOx D hf).mapCode p))).mpr
  refine ⟨0,fun x _ => ?_⟩
  change expFun (intFun (p.rep x)) - 0 ∈ unitCoeff D X x
  rw [expFun_int, sub_zero]
  exact (unitCoeff D X x).zero_mem

theorem expHOne_kernel (U : Opens X) (a : HOne (oxCoeff D X) U) :
    (expCoeff D X).mapHOne U a = clQ (unrestricted (unitCoeff D X) U 0) ↔
      ∃ n, (integerToOx D hf).mapHOne U n = a := by
  constructor
  · refine Quot.inductionOn a ?_
    intro p h
    obtain ⟨n,hn⟩ := expCode_kernel D hf p h.symm
    exact ⟨clQ n,hn⟩
  · rintro ⟨n,rfl⟩
    exact expHOne_integer D hf U n

def trivialUnitGerm (s : S) : ContinuousGerm hf (unitCoeff D X) s :=
  openGerm hf _ ⊤ (clQ (unrestricted _ _ 0)) (show s ∈ (⊤ : Opens S) from trivial)

theorem trivialUnitGerm_open (U : Opens S) {s : S} (hs : s ∈ U) :
    trivialUnitGerm D hf s =
      openGerm hf (unitCoeff D X) U (clQ (unrestricted _ _ 0)) hs :=
  Quot.sound ⟨le_top,rfl⟩

theorem expGerm_integer (s : S)
    (n : ContinuousGerm hf (invCoeff f integerGerms integerCoordinates) s) :
    (expCoeff D X).mapGerm hf s ((integerToOx D hf).mapGerm hf s n) =
      trivialUnitGerm D hf s := by
  refine Quot.inductionOn n ?_
  rintro ⟨V,hv,n⟩
  change openGerm hf (unitCoeff D X) V
    ((expCoeff D X).mapHOne _ ((integerToOx D hf).mapHOne _ n)) hv = _
  rw [expHOne_integer D hf, trivialUnitGerm_open D hf V hv]

/-- Exactness at the actual structure-sheaf direct image, at every stalk. -/
theorem expGerm_kernel (s : S) (a : ContinuousGerm hf (oxCoeff D X) s) :
    (expCoeff D X).mapGerm hf s a = trivialUnitGerm D hf s ↔
      ∃ n, (integerToOx D hf).mapGerm hf s n = a := by
  constructor
  · refine Quot.inductionOn a ?_
    rintro ⟨V,hv,u⟩ h
    change openGerm hf (unitCoeff D X) V ((expCoeff D X).mapHOne _ u) hv = _ at h
    rw [trivialUnitGerm_open D hf V hv] at h
    obtain ⟨U,hs,i,j,he⟩ := (openGerms_equal hf _ _ _ _).mp h
    rw [MapsCoeff.mapHOne_res] at he
    obtain ⟨n,hn⟩ := (expHOne_kernel D hf _ _).mp he
    refine ⟨openGerm hf _ U n hs,?_⟩
    rw [MapsCoeff.mapGerm_open,hn]
    exact (Quot.sound ⟨i,rfl⟩).symm
  · rintro ⟨n,rfl⟩
    exact expGerm_integer D hf s n

lemma ox_germ_congr {x : X} {u v : X → ℂ} (h : u ∈ oxCoeff D X x)
    (e : v =ᶠ[𝓝 x] u) : v ∈ oxCoeff D X x := by
  change ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ u y at h
  exact (h.and e.eventually_nhds).mono fun _ hy => hy.1.congr_of_eventuallyEq hy.2

theorem continuous_log_analytic {x : X} (u : X → ℂ) (h : ContinuousAt u x)
    (he : expFun u ∈ unitCoeff D X x) : u ∈ oxCoeff D X x := by
  obtain ⟨n,hn⟩ := local_integer_difference D u he
  have hv : ContinuousAt (u - intFun n) x := by
    change ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,ℂ) ⊤ (u - intFun n) y at hn
    exact hn.self_of_nhds.continuousAt
  have hc : ContinuousAt (intFun n) x := by
    simpa only [sub_sub_cancel] using h.sub hv
  have hi : ContinuousAt n x :=
    Complex.isClosedEmbedding_intCast.isInducing.continuousAt_iff.mpr hc
  have heq : ∀ᶠ z in 𝓝 x, n z = n x :=
    hi.eventually (isOpen_discrete ({n x} : Set ℤ) |>.eventually_mem (Set.mem_singleton _))
  have hm : (fun _ : X => (n x : ℂ)) ∈ oxCoeff D X x :=
    Eventually.of_forall fun _ => contMDiffAt_const
  apply ox_germ_congr D ((oxCoeff D X x).add_mem hn hm)
  filter_upwards [heq] with y hy
  change u y = (u y - ↑(n y)) + ↑(n x)
  rw [hy, sub_add_cancel]

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
