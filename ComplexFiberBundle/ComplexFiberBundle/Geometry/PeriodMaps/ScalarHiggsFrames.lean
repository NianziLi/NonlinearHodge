import ComplexFiberBundle.Geometry.PeriodMaps.DegreeZeroPicardSections
import ComplexFiberBundle.Geometry.PeriodMaps.CurveHodgeCoefficientSequence

noncomputable section

open Filter Topology TopologicalSpace Set
open scoped Manifold
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RelativeDifferential

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.ScalarHiggs

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {D E X S : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace D X] [TopologicalSpace S] [ChartedSpace E S]
  {f : X → S} {U V : Opens X} {L N : Cech.Cocycle (unitCoeff D X) U}

/-- Local matrices of a homomorphism L → L ⊗ Ω¹ in line frames and
relative charts. A change of line frame acts on both source and target.
The coefficient on the basis vector is a holomorphic germ. -/
structure Field (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    (f : X → S) (L : Cech.Cocycle (unitCoeff D X) U) where
  coeff : L.I → (x : X) → Projection D E f x → X → ℂ →ₗ[ℂ] ℂ
  support : ∀ i x a z, ¬(z ∈ U ∧ z ∈ L.patch i ∧ z ∈ a.c.source) → coeff i x a z = 0
  hol : ∀ i x a z, z ∈ U → z ∈ L.patch i → z ∈ a.c.source →
    analyticGerms D z ↑(fun t => coeff i x a t 1)
  change : ∀ i j x (a : Projection D E f x) y (b : Projection D E f y) z,
    z ∈ U → z ∈ L.patch i → z ∈ L.patch j → z ∈ a.c.source → z ∈ b.c.source →
    ∀ s, coeff i x a z (uval (L.val i j z) * s) =
      uval (L.val i j z) * (a.deriv (fun t => (b.c t).2) z * coeff j y b z s)

theorem matrix (T : ℂ →ₗ[ℂ] ℂ) (s : ℂ) : T s = s * T 1 := by
  simpa only [smul_eq_mul,mul_one] using T.map_smul s (1 : ℂ)

theorem Field.jacobian (w : Field E f L) {i j : L.I} {x y z : X}
    (a : Projection D E f x) (b : Projection D E f y)
    (hz : z ∈ U) (hi : z ∈ L.patch i) (hj : z ∈ L.patch j)
    (ha : z ∈ a.c.source) (hb : z ∈ b.c.source) :
    w.coeff i x a z 1 = a.deriv (fun t => (b.c t).2) z * w.coeff j y b z 1 := by
  have h := w.change i j x a y b z hz hi hj ha hb 1
  rw [mul_one,matrix (w.coeff i x a z)] at h
  exact mul_left_cancel₀ (uval_ne _) h

theorem Field.independent (w : Field E f L) {i j : L.I} {x z : X}
    (a : Projection D E f x) (hz : z ∈ U) (hi : z ∈ L.patch i) (hj : z ∈ L.patch j)
    (ha : z ∈ a.c.source) : w.coeff i x a z 1 = w.coeff j x a z 1 := by
  simpa only [a.deriv_vertical ha,one_mul] using w.jacobian a a hz hi hj ha ha

def value (w : Field E f L) (x : X) (a : Projection D E f x) (z : X) : ℂ := by
  classical
  exact if h : z ∈ U then w.coeff (L.cover z h).choose x a z 1 else 0

theorem value_on (w : Field E f L) {i : L.I} {x z : X} (a : Projection D E f x)
    (hz : z ∈ U) (hi : z ∈ L.patch i) (ha : z ∈ a.c.source) :
    value w x a z = w.coeff i x a z 1 := by
  rw [value,dite_eq_left hz]
  exact w.independent a hz (L.cover z hz).choose_spec hi ha

def glue (w : Field E f L) : Omega D E f U where
  coeff := value w
  support x a z h := by
    by_cases hz : z ∈ U
    · rw [value,dite_eq_left hz,w.support _ _ _ _ (fun he => h ⟨hz,he.2.2⟩)]
      rfl
    rw [value,dite_eq_right hz]
  hol x a z hz ha := by
    obtain ⟨i,hi⟩ := L.cover z hz
    have he : value w x a =ᶠ[𝓝 z] fun t => w.coeff i x a t 1 := by
      filter_upwards [U.isOpen.eventually_mem hz,(L.patch i).isOpen.eventually_mem hi,
        a.c.open_source.eventually_mem ha] with t ht ti ta
      exact value_on w a ht ti ta
    rw [Germ.coe_eq.mpr he]
    exact w.hol i x a z hz hi ha
  change x a y b z hz ha hb := by
    obtain ⟨i,hi⟩ := L.cover z hz
    rw [value_on w a hz hi ha,value_on w b hz hi hb]
    exact w.jacobian a b hz hi hi ha hb

/-- Tensoring the identity by a relative form. -/
def idTensor (L : Cech.Cocycle (unitCoeff D X) U) (t : Omega D E f U) : Field E f L := by
  classical
  refine ⟨fun i x a z => if z ∈ L.patch i then
    (t.coeff x a z) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) else 0,?_,?_,?_⟩
  · intro i x a z h
    by_cases hi : z ∈ L.patch i
    · rw [ite_eq_left hi,t.support _ _ _ (fun he => h ⟨he.1,hi,he.2⟩),zero_smul]
    rw [ite_eq_right hi]
  · intro i x a z hz hi ha
    have he : (fun r => (if r ∈ L.patch i then
        (t.coeff x a r) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) else 0) 1) =ᶠ[𝓝 z] t.coeff x a := by
      filter_upwards [(L.patch i).isOpen.eventually_mem hi] with r hr
      rw [ite_eq_left (show r ∈ L.patch i from hr),LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]
    rw [Germ.coe_eq.mpr he]
    exact t.hol x a z hz ha
  · intro i j x a y b z hz hi hj ha hb s
    simp only [ite_eq_left hi,ite_eq_left hj,LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul,
      t.change x a y b z hz ha hb]
    ring

theorem idTensor_on (L : Cech.Cocycle (unitCoeff D X) U) (t : Omega D E f U)
    {i : L.I} {x z : X} (a : Projection D E f x) (hi : z ∈ L.patch i) (s : ℂ) :
    (idTensor L t).coeff i x a z s = t.coeff x a z * s := by
  simp [idTensor,hi]

theorem Field.ext {v w : Field E f L}
    (h : ∀ i x (a : Projection D E f x) z, z ∈ U → z ∈ L.patch i → z ∈ a.c.source →
      v.coeff i x a z 1 = w.coeff i x a z 1) : v = w := by
  have he : v.coeff = w.coeff := by
    funext i x a z
    by_cases hm : z ∈ U ∧ z ∈ L.patch i ∧ z ∈ a.c.source
    · apply LinearMap.ext
      intro s
      rw [matrix _ s,matrix (w.coeff i x a z) s,h i x a z hm.1 hm.2.1 hm.2.2]
    rw [v.support _ _ _ _ hm,w.support _ _ _ _ hm]
  cases v
  cases w
  cases he
  rfl

def scalar (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    (f : X → S) (L : Cech.Cocycle (unitCoeff D X) U) : Field E f L ≃ Omega D E f U where
  toFun := glue
  invFun := idTensor L
  left_inv w := by
    apply Field.ext
    intro i x a z hz hi ha
    rw [idTensor_on L _ a hi,mul_one]
    exact value_on w a hz hi ha
  right_inv t := by
    apply Omega.ext
    intro x a z hz ha
    obtain ⟨i,hi⟩ := L.cover z hz
    exact (value_on (idTensor L t) a hz hi ha).trans
      ((idTensor_on L t a hi _).trans (mul_one _))

theorem scalar_apply (w : Field E f L) {i : L.I} {x z : X} (a : Projection D E f x)
    (hz : z ∈ U) (hi : z ∈ L.patch i) (ha : z ∈ a.c.source) (s : ℂ) :
    w.coeff i x a z s = (scalar E f L w).coeff x a z * s := by
  rw [matrix,mul_comm]
  exact congrArg (· * s) (value_on w a hz hi ha).symm

def resField (i : V ≤ U) (L : Cech.Cocycle (unitCoeff D X) U) (w : Field E f L) :
    Field E f (Cech.shrink i L) := (scalar E f _).symm (Omega.res i (scalar E f L w))

theorem scalar_res (i : V ≤ U) (L : Cech.Cocycle (unitCoeff D X) U) (w : Field E f L) :
    scalar E f (Cech.shrink i L) (resField i L w) = Omega.res i (scalar E f L w) :=
  (scalar E f _).apply_symm_apply _

theorem resField_apply (i : V ≤ U) (w : Field E f L) {j : L.I} {x z : X}
    (a : Projection D E f x) (hz : z ∈ V) (hj : z ∈ L.patch j) (ha : z ∈ a.c.source) (s : ℂ) :
    (resField i L w).coeff j x a z s = w.coeff j x a z s := by
  classical
  rw [scalar_apply _ a hz (show z ∈ (Cech.shrink i L).patch j from hj) ha,scalar_res,
    scalar_apply w a (i hz) hj ha]
  simp only [Omega.res,ite_eq_left hz]

/-- The field evaluated on a relative tangent vector in a local line frame. -/
def eval (w : Field E f L) (i : L.I) (x : X) (a : Projection D E f x) (u s : ℂ)
    (y : X) : ℂ := u * w.coeff i x a y s

/-- The exterior square as a commutator of fiber endomorphisms. -/
def Integrable (w : Field E f L) : Prop :=
  ∀ i x (a : Projection D E f x) z, z ∈ U → z ∈ L.patch i → z ∈ a.c.source →
    ∀ u v s : ℂ, eval w i x a u (eval w i x a v s z) z -
      eval w i x a v (eval w i x a u s z) z = 0

theorem integrable (w : Field E f L) : Integrable w := by
  intro i x a z hz hi ha u v s
  simp only [eval,scalar_apply w a hz hi ha]
  ring

/-- Tensor product of two holomorphic line cocycles over the intersection cover. -/
def tensor (L N : Cech.Cocycle (unitCoeff D X) U) : Cech.Cocycle (unitCoeff D X) U where
  I := L.I × N.I
  patch i := L.patch i.1 ⊓ N.patch i.2
  cover z hz := by
    obtain ⟨i,hi⟩ := L.cover z hz
    obtain ⟨j,hj⟩ := N.cover z hz
    exact ⟨(i,j),hi,hj⟩
  val i j := L.val i.1 j.1 + N.val i.2 j.2
  reg i j z hz hi hj := (unitCoeff D X z).add_mem
    (L.reg _ _ _ hz hi.1 hj.1) (N.reg _ _ _ hz hi.2 hj.2)
  cycle i j k z hz hi hj hk := by
    simp only [Pi.add_apply]
    rw [add_add_add_comm,L.cycle _ _ _ _ hz hi.1 hj.1 hk.1,N.cycle _ _ _ _ hz hi.2 hj.2 hk.2]

theorem tensor_val (L N : Cech.Cocycle (unitCoeff D X) U) (i j : (tensor L N).I) (z : X) :
    uval ((tensor L N).val i j z) = uval (L.val i.1 j.1 z) * uval (N.val i.2 j.2 z) := rfl

theorem lineClasses_tensor (L N : Cech.Cocycle (unitCoeff D X) U) :
    lineClasses D U (Cech.cl (tensor L N)) =
      classSum (lineClasses D U (Cech.cl L)) (lineClasses D U (Cech.cl N)) := by
  let T := tensor L N
  let t := fun i : T.I => freeLift L i.1 + freeLift N i.2
  have hs : Splits T t := by
    intro i j x hx hi hj
    change (freeLift L j.1 x + freeLift N j.2 x) - (freeLift L i.1 x + freeLift N i.2 x) =
      L.val i.1 j.1 x + N.val i.2 j.2 x
    rw [← freeLift_diff L _ _ _ hx hi.1 hj.1,← freeLift_diff N _ _ _ hx hi.2 hj.2]
    abel
  change GeometricLeray.comparison (unitCompare D) (Cech.cl T) = _
  rw [comparison_rep _ T t hs]
  apply Quot.sound
  refine ⟨0,fun x hx => ?_⟩
  change selected L (freeLift L) x + selected N (freeLift N) x - selected T t x - 0 ∈
    unitCoeff D X x
  rw [selected_on T t x hx,sub_zero]
  let i := pick T x hx
  have hi : x ∈ T.patch i := pick_mem T x hx
  have hL := primitive_on_patch (unitCompare D) L _ (freeLift_diff L) _ x hx hi.1
  have hN := primitive_on_patch (unitCompare D) N _ (freeLift_diff N) _ x hx hi.2
  rw [show t (pick T x hx) = freeLift L i.1 + freeLift N i.2 from rfl,
      add_sub_add_comm]
  exact (unitCoeff D X x).add_mem hL hN

def twist (N : Cech.Cocycle (unitCoeff D X) U) (w : Field E f L) :
    Field E f (tensor L N) := (scalar E f _).symm (scalar E f L w)

theorem scalar_twist (N : Cech.Cocycle (unitCoeff D X) U) (w : Field E f L) :
    scalar E f (tensor L N) (twist N w) = scalar E f L w := (scalar E f _).apply_symm_apply _

theorem twist_apply (N : Cech.Cocycle (unitCoeff D X) U) (w : Field E f L)
    {i : L.I} {j : N.I} {x z : X} (a : Projection D E f x)
    (hz : z ∈ U) (hi : z ∈ L.patch i) (hj : z ∈ N.patch j) (ha : z ∈ a.c.source)
    (s t : ℂ) : (twist N w).coeff (i,j) x a z (s * t) = w.coeff i x a z s * t := by
  have h : z ∈ (tensor L N).patch (i,j) := ⟨hi,hj⟩
  rw [scalar_apply _ a hz h ha,scalar_twist,scalar_apply w a hz hi ha,mul_assoc]

/-- A line bundle isomorphism in both original trivializations. On
the intersection indexed by (i,k), the coordinate in N is multiplied
by a(i,k) to give the coordinate in L. We use additive notation for
the group of units. -/
structure FrameIso (L N : Cech.Cocycle (unitCoeff D X) U) where
  a : L.I → N.I → X → UnitValue
  hol : ∀ i k z, z ∈ U → z ∈ L.patch i → z ∈ N.patch k → a i k ∈ unitCoeff D X z
  change : ∀ i j k l z, z ∈ U → z ∈ L.patch i → z ∈ L.patch j →
    z ∈ N.patch k → z ∈ N.patch l →
    N.val k l z = L.val i j z + (a j l z - a i k z)

theorem FrameIso.square (b : FrameIso L N) {i j : L.I} {k l : N.I} {z : X}
    (hz : z ∈ U) (hi : z ∈ L.patch i) (hj : z ∈ L.patch j)
    (hk : z ∈ N.patch k) (hl : z ∈ N.patch l) :
    uval (b.a i k z) * uval (N.val k l z) = uval (L.val i j z) * uval (b.a j l z) := by
  change uval (b.a i k z + N.val k l z) = uval (L.val i j z + b.a j l z)
  apply congrArg uval
  rw [b.change i j k l z hz hi hj hk hl]
  abel

/-- Common refinement agrees with the all-cover equivalence relation.
In the reverse direction use the unrestricted lifts and then check that
the resulting changes of coordinates are holomorphic units. -/
theorem frameIso_iff : Nonempty (FrameIso L N) ↔ Cech.cl L = Cech.cl N := by
  constructor
  · rintro ⟨b⟩
    let T : Cech.Cocycle (unitCoeff D X) U := {
      I := L.I × N.I
      patch := (tensor L N).patch
      cover := (tensor L N).cover
      val := fun i j => L.val i.1 j.1
      reg := fun _ _ _ hz hi hj => L.reg _ _ _ hz hi.1 hj.1
      cycle := fun _ _ _ _ hz hi hj hk => L.cycle _ _ _ _ hz hi.1 hj.1 hk.1 }
    have hL : Cech.Step L T := by
      refine ⟨Prod.fst,fun _ => 0,fun _ _ h => h.1,fun _ z _ _ => (unitCoeff D X z).zero_mem,?_⟩
      intro i j z _ _ _
      simp [T]
    have hN : Cech.Step N T := by
      refine ⟨Prod.snd,fun i => -b.a i.1 i.2,fun _ _ h => h.2,
        fun _ z hz hi => (unitCoeff D X z).neg_mem (b.hol _ _ z hz hi.1 hi.2),?_⟩
      intro i j z hz hi hj
      change L.val i.1 j.1 z = N.val i.2 j.2 z + (-b.a j.1 j.2 z - -b.a i.1 i.2 z)
      rw [b.change _ _ _ _ _ hz hi.1 hj.1 hi.2 hj.2]
      abel
    exact (Quot.sound hL).trans (Quot.sound hN).symm
  · intro h
    have he := congrArg (lineClasses D U) h
    obtain ⟨u,hu⟩ := (eq_classes
      (encode (unitCompare D) L _ (freeLift_diff L))
      (encode (unitCompare D) N _ (freeLift_diff N))).mp he
    refine ⟨⟨fun i k => freeLift N k - freeLift L i - u,?_,?_⟩⟩
    · intro i k z hz hi hk
      have hL := primitive_on_patch (unitCompare D) L _ (freeLift_diff L) i z hz hi
      have hN := primitive_on_patch (unitCompare D) N _ (freeLift_diff N) k z hz hk
      have hh : selected N (freeLift N) z - selected L (freeLift L) z - u ∈
          unitCoeff D X z := hu z hz
      rw [show freeLift N k - freeLift L i - u =
          (selected N (freeLift N) z - selected L (freeLift L) z - u) +
          (selected L (freeLift L) z - freeLift L i) -
          (selected N (freeLift N) z - freeLift N k) by abel]
      exact (unitCoeff D X z).sub_mem ((unitCoeff D X z).add_mem hh hL) hN
    · intro i j k l z hz hi hj hk hl
      simp only [Pi.sub_apply]
      rw [← freeLift_diff N _ _ _ hz hk hl,← freeLift_diff L _ _ _ hz hi hj]
      abel

/-- Intertwining of the local linear maps under the given isomorphism. -/
def Carries (b : FrameIso L N) (w : Field E f L) (v : Field E f N) : Prop :=
  ∀ i k x (a : Projection D E f x) z, z ∈ U → z ∈ L.patch i → z ∈ N.patch k →
    z ∈ a.c.source → ∀ s,
      w.coeff i x a z (uval (b.a i k z) * s) = uval (b.a i k z) * v.coeff k x a z s

theorem carries_iff (b : FrameIso L N) (w : Field E f L) (v : Field E f N) :
    Carries b w v ↔ scalar E f L w = scalar E f N v := by
  constructor
  · intro h
    apply Omega.ext
    intro x a z hz ha
    obtain ⟨i,hi⟩ := L.cover z hz
    obtain ⟨k,hk⟩ := N.cover z hz
    have e := h i k x a z hz hi hk ha 1
    rw [scalar_apply w a hz hi ha,scalar_apply v a hz hk ha,mul_one,mul_one,mul_comm] at e
    exact mul_left_cancel₀ (uval_ne _) e
  · intro he i k x a z hz hi hk ha s
    rw [scalar_apply w a hz hi ha,scalar_apply v a hz hk ha,he]
    ring

theorem isom_iff (w : Field E f L) (v : Field E f N) :
    (∃ b : FrameIso L N, Carries b w v) ↔
      Cech.cl L = Cech.cl N ∧ scalar E f L w = scalar E f N v := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨frameIso_iff.mp ⟨b⟩,(carries_iff b w v).mp h⟩
  · rintro ⟨h,he⟩
    obtain ⟨b⟩ := frameIso_iff.mpr h
    exact ⟨b,(carries_iff b w v).mpr he⟩

/-- Transport of the Higgs field by a line isomorphism. -/
def transport (_b : FrameIso L N) : Field E f L ≃ Field E f N :=
  (scalar E f L).trans (scalar E f N).symm

theorem transport_spec (b : FrameIso L N) (w : Field E f L) (v : Field E f N) :
    transport b w = v ↔ Carries b w v := by
  rw [carries_iff]
  exact (scalar E f N).symm_apply_eq

/-- In the refinement-and-coboundary presentation of a Čech step,
the transported section intertwines the given local basis changes. -/
theorem step_compatible (w : Field E f L) (r : N.I → L.I) (a : N.I → X → UnitValue)
    (hr : ∀ k, N.patch k ≤ L.patch (r k))
    (ha : ∀ k z, z ∈ U → z ∈ N.patch k → a k ∈ unitCoeff D X z)
    (hc : ∀ i j z, z ∈ U → z ∈ N.patch i → z ∈ N.patch j →
      N.val i j z = L.val (r i) (r j) z + (a j z - a i z)) :
    ∃! v : Field E f N, (∃ b : FrameIso L N, Carries b w v) ∧
      ∀ k x (c : Projection D E f x) z, z ∈ U → z ∈ N.patch k → z ∈ c.c.source →
        ∀ s, w.coeff (r k) x c z (uval (a k z) * s) = uval (a k z) * v.coeff k x c z s := by
  have h : Cech.Step L N := ⟨r,a,hr,ha,hc⟩
  let v := (scalar E f N).symm (scalar E f L w)
  have he : scalar E f N v = scalar E f L w := (scalar E f N).apply_symm_apply _
  refine ⟨v,⟨(isom_iff w v).mpr ⟨Quot.sound h,he.symm⟩,?_⟩,?_⟩
  · intro k x c z hz hk hz' s
    rw [scalar_apply w c hz (hr k hk) hz',scalar_apply v c hz hk hz',he]
    ring
  · intro u hu
    exact (scalar E f N).injective (((isom_iff w u).mp hu.1).2.symm.trans he.symm)

/-- The local homomorphism sends holomorphic sections to holomorphic
sections. Its action on the coefficient s is O-linear by multiplication. -/
theorem Field.on_sections (w : Field E f L) {i : L.I} {x z : X}
    (a : Projection D E f x) (hz : z ∈ U) (hi : z ∈ L.patch i) (ha : z ∈ a.c.source)
    (s : X → ℂ) (hs : analyticGerms D z ↑s) :
    analyticGerms D z ↑(fun t => w.coeff i x a t (s t)) ∧
      ∀ u : X → ℂ, (fun t => w.coeff i x a t (u t * s t)) =
        (fun t => u t * w.coeff i x a t (s t)) := by
  constructor
  · rw [show (fun t => w.coeff i x a t (s t)) =
        (fun t => s t * w.coeff i x a t 1) from funext fun t => matrix _ _]
    apply (analyticGerms_iff D z _).mpr
    filter_upwards [(analyticGerms_iff D z s).mp hs,
      (analyticGerms_iff D z _).mp (w.hol i x a z hz hi ha)] with t ht ht'
    exact ht.mul ht'
  · intro u
    funext t
    exact (w.coeff i x a t).map_smul (u t) (s t)

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.ScalarHiggs
end

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open scoped TensorProduct
open LocalSheaf
namespace ScalarHiggs
open Flat RelativeDifferential

open MovingData
variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

/-- Restriction of periods is the ordinary restriction of the kernel sheaf. -/
def resPeriods {U V : Opens S} (i : U ≤ V) (x : periodModule hf family V) :
    periodModule hf family U :=
  LocalSheaf.restrict (P := kerReg E D hf (productsOfCurve family)) i x

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem resPeriods_apply {U V : Opens S} (i : U ≤ V) (x : periodModule hf family V) (u : U) :
    (resPeriods hf family i x).val u = x.val ⟨u.val,i u.property⟩ := rfl

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem inclusion_res {U V : Opens S} (i : U ≤ V) (x : periodModule hf family V) :
    inclusion hf family U (resPeriods hf family i x) =
      LocalSheaf.restrict (P := sourceReg E (productsOfCurve family)) i
        (inclusion hf family V x) := rfl

omit [T2Space X] in
theorem periodsEquiv_res {U V : Opens S} (i : U ≤ V)
    (w : Omega D E f (preOpen hf.continuous V)) :
    resPeriods hf family i (periodsEquiv hf family surj dim V w) =
      periodsEquiv hf family surj dim U (Omega.res (pre_le hf.continuous i) w) := by
  apply inclusion_injective hf family U
  rw [inclusion_res,periodsEquiv_apply,periodsEquiv_apply]
  exact (periods_res D E family hf surj dim i w).symm

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem flatEquiv_inclusion (V : Opens S) (a : periodModule hf family V) :
    flatEquiv E family V (inclusion hf family V a) =
      imageSections (productsOfCurve family) (analytic_local E) (analyticCoordinates E) V
        (forgetKernel hf family V a) := by
  change imageSections (productsOfCurve family) (analytic_local E) (analyticCoordinates E) V
      (((eta_iso E (productsOfCurve family)).onOpen V)
        (((eta_iso E (productsOfCurve family)).onOpen V).symm (forgetKernel hf family V a))) = _
  rw [LinearEquiv.apply_symm_apply]

section Pull
variable {T Y Z F : Type} [TopologicalSpace T] [TopologicalSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [T2Space Y] [ChartedSpace Z Y] [IsManifold 𝓘(ℂ,Z) 1 Y]
  [ChartedSpace F T] [IsManifold 𝓘(ℂ,F) 1 T]
  {h : Y → T} {g : T → S} {e : Y → X}
  (q : PullSquare f h e g)
  (hh : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,F) ⊤ h)
  (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e)
  (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
  (family' : SmoothProjectiveCurves h)
  (surj' : ∀ y, Function.Surjective (mfderiv 𝓘(ℂ,Z) 𝓘(ℂ,F) h y))
  (dim' : 1 = Module.finrank ℂ Z - Module.finrank ℂ F)

/-- The pullback of a period section is induced by the pullback of its
unique relative holomorphic form. -/
def pullPeriods (V : Opens S) (x : periodModule hf family V) :
    periodModule hh family' (along g q.hg V) :=
  periodsEquiv hh family' surj' dim' (along g q.hg V)
    (omegaPull D E hf Z F q hg he hh surj dim V ((periodsEquiv hf family surj dim V).symm x))

omit [T2Space X] [T2Space Y] in
theorem pullPeriods_form (V : Opens S) (w : Omega D E f (preOpen hf.continuous V)) :
    pullPeriods hf family surj dim q hh he hg family' surj' dim' V
      (periodsEquiv hf family surj dim V w) =
    periodsEquiv hh family' surj' dim' (along g q.hg V)
      (omegaPull D E hf Z F q hg he hh surj dim V w) := by
  rw [pullPeriods,Equiv.symm_apply_apply]

omit [T2Space X] [T2Space Y] in
theorem inclusion_pull (V : Opens S) (x : periodModule hf family V) :
    inclusion hh family' (along g q.hg V)
      (pullPeriods hf family surj dim q hh he hg family' surj' dim' V x) =
    flatPull E family F family' q hg V (inclusion hf family V x) := by
  obtain ⟨w,rfl⟩ := (periodsEquiv hf family surj dim V).surjective x
  rw [pullPeriods_form,periodsEquiv_apply,periodsEquiv_apply]
  exact (periods_pull (D := D) (E := E) (family := family) (hf := hf) (surj := surj)
    (dim := dim) (Z := Z) (F := F) (family' := family') (q := q) (hg := hg)
    (he := he) (hh := hh) (surj' := surj') (dim' := dim') V w).symm

omit [T2Space X] [T2Space Y] in
theorem pullPeriods_apply (V : Opens S) (x : periodModule hf family V)
    (t : ↥(along g q.hg V)) :
    (pullPeriods hf family surj dim q hh he hg family' surj' dim' V x).val t =
      kernelGermLinear q (productsOfCurve family) (productsOfCurve family')
        hg hf hh he t.val (x.val ⟨g t.val,t.property⟩) := by
  let U := along g q.hg V
  let y := pullPeriods hf family surj dim q hh he hg family' surj' dim' V x
  have eq : flatEquiv F family' U (inclusion hh family' U y) =
      flatEquiv F family' U (flatPull E family F family' q hg V (inclusion hf family V x)) :=
    congrArg (flatEquiv F family' U)
      (inclusion_pull hf family surj dim q hh he hg family' surj' dim' V x)
  unfold flatPull at eq
  dsimp only [U] at eq
  rw [Equiv.apply_symm_apply,flatEquiv_inclusion,flatEquiv_inclusion] at eq
  apply Subtype.ext
  exact congrArg (fun a : continuousSections family'.continuous (basic F h) U => a.val t) eq

end Pull

/-- Restriction on the coefficient ring of a period frame. -/
def resScalar (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    {U V : Opens S} (i : U ≤ V) (x : ↥((ring_O E).sectionRing V)) :
    ↥((ring_O E).sectionRing U) :=
  LocalSheaf.restrict (P := OReg E) i x

/-- The module of regular sections of the germwise kernel agrees on
every open with the kernel of the coefficient map on sections. -/
def periodKerEquiv (V : Opens S) :
    periodModule hf family V ≃ₗ[(ring_O E).sectionRing V]
      ↥(LinearMap.ker (hodgeLinear D E family hf V)) := by
  let L := inclusion hf family V
  have hL (x) : L x ∈ LinearMap.ker (hodgeLinear D E family hf V) := by
    rw [← inclusion_exact hf family V]
    exact ⟨x,rfl⟩
  refine LinearEquiv.ofBijective (L.codRestrict _ hL) ⟨?_,?_⟩
  · intro x y e
    exact inclusion_injective hf family V (congrArg Subtype.val e)
  · intro z
    have hz : z.val ∈ LinearMap.range (inclusion hf family V) :=
      (inclusion_exact hf family V).ge z.property
    obtain ⟨x,hx⟩ := hz
    exact ⟨x,Subtype.ext hx⟩

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem periodKerEquiv_at (V : Opens S) (x : periodModule hf family V) (t : V) :
    (((eta_iso E (productsOfCurve family)).onOpen V)
      (periodKerEquiv hf family V x).val).val t = (x.val t).val := by
  let e := (eta_iso E (productsOfCurve family)).onOpen V
  change (e (e.symm (forgetKernel hf family V x))).val t = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

include surj dim in
/-- One period frame works on every subopen of the same neighborhood.
Its coordinates commute with every restriction, including those to
disconnected open sets. -/
theorem local_period_frames (s : S) :
    ∃ (V : Opens S) (n : ℕ), s ∈ V ∧
      ∃ B : ∀ U : Opens S, U ≤ V →
        periodModule hf family U ≃ₗ[(ring_O E).sectionRing U]
          (Fin n → ↥((ring_O E).sectionRing U)),
        ∀ (W U : Opens S) (j : W ≤ U) (i : U ≤ V)
          (x : periodModule hf family U) (k : Fin n),
          B W (j.trans i) (resPeriods hf family j x) k =
            resScalar E j (B U i x k) := by
  obtain ⟨V,n,a,hs,hc,_,hu⟩ := (holomorphic_hodge_bundles hf family surj dim).1 s
  choose ha h₀ using hu
  let B := fun (U : Opens S) (i : U ≤ V) =>
    (periodKerEquiv hf family U).trans
      (LinearEquiv.ofBijective (kernelCoordinates hf family i a (ha U i)) (h₀ U i).2.1)
  refine ⟨V,n,hs,B,?_⟩
  intro W U j i x k
  apply Subtype.ext
  funext t
  let u : U := ⟨t.val,j t.property⟩
  change (kernelCoordinates hf family (j.trans i) a (ha W (j.trans i))
      (periodKerEquiv hf family W (resPeriods hf family j x)) k).val t =
    (kernelCoordinates hf family i a (ha U i) (periodKerEquiv hf family U x) k).val u
  have ht := hc t.val ((j.trans i) t.property)
  rw [kernelCoordinates_at hf family (j.trans i) a (ha W (j.trans i)) _ t ht k,
      kernelCoordinates_at hf family i a (ha U i) _ u ht k,
      periodKerEquiv_at,periodKerEquiv_at]
  rfl

end ScalarHiggs
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open scoped TensorProduct
open LocalSheaf
open Flat RelativeDifferential
namespace ScalarHiggs

open MovingData
variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)


section Pull
variable {Y Z : Type} [TopologicalSpace Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [ChartedSpace Z Y] {e : Y → X}
  (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e)
  {U : Opens X} {W : Opens Y} (i : ∀ y ∈ W, e y ∈ U)

/-- Pullback of a holomorphic transition cocycle to an arbitrary
open contained in the inverse image. -/
def pullLine (L : Cech.Cocycle (unitCoeff D X) U) :
    Cech.Cocycle (unitCoeff Z Y) W where
  I := L.I
  patch j := preOpen he.continuous (L.patch j)
  cover y hy := L.cover (e y) (i y hy)
  val j k := L.val j k ∘ e
  reg j k y hy hj hk := unitCoeff_pull D Z he y _ (L.reg j k _ (i y hy) hj hk)
  cycle j k l y hy hj hk hl := L.cycle j k l _ (i y hy) hj hk hl

omit [T2Space X] [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X] in
theorem pullLine_class (L : Cech.Cocycle (unitCoeff D X) U)
    (p : Code (unitCoeff Z Y) W)
    (hp : ∀ y ∈ W, p.rep y = selected L (freeLift L) (e y) ∘ e) :
    lineClasses Z W (Cech.cl (pullLine he i L)) = clQ p := by
  let M := pullLine he i L
  let t : M.I → Y → UnitValue := fun j => freeLift L j ∘ e
  have ht : Splits M t :=
    fun j k y hy hj hk => freeLift_diff L j k _ (i y hy) hj hk
  change GeometricLeray.comparison (unitCompare Z) (Cech.cl M) = _
  rw [comparison_rep _ M t ht]
  apply Quot.sound
  refine ⟨0,fun y hy => ?_⟩
  change p.rep y - selected M t y - 0 ∈ unitCoeff Z Y y
  rw [hp y hy,sub_zero]
  rw [selected_on L _ _ (i y hy),← neg_sub]
  exact (unitCoeff Z Y y).neg_mem
    (primitive_on_patch (unitCompare Z) M t ht (pick L (e y) (i y hy)) y hy
      (pick_mem L (e y) (i y hy)))
end Pull

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem pullLine_base {V : Opens S} (L : Cech.Cocycle (unitCoeff E S) V) :
    lineClasses D (preOpen hf.continuous V)
      (Cech.cl (pullLine hf (W := preOpen hf.continuous V) (fun _ h => h) L)) =
      pullBase hf.continuous (unitCoeff_pull E D hf) V (lineClasses E V (Cech.cl L)) := by
  change _ = pullBase _ _ _ (GeometricLeray.comparison (unitCompare E) (Cech.cl L))
  rw [comparison_rep _ L (freeLift L) (freeLift_diff L)]
  exact pullLine_class _ _ L (pullBaseCode hf.continuous (unitCoeff_pull E D hf)
    (encode (unitCompare E) L (freeLift L) (freeLift_diff L))) (fun _ _ => rfl)
variable {T Y Z F : Type} [TopologicalSpace T] [TopologicalSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [T2Space Y] [ChartedSpace Z Y] [IsManifold 𝓘(ℂ,Z) 1 Y]
  [ChartedSpace F T] [IsManifold 𝓘(ℂ,F) 1 T]
  {h : Y → T} {g : T → S} {e : Y → X}
  (q : PullSquare f h e g)
  (hh : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,F) ⊤ h)
  (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e)
  (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
  (family' : SmoothProjectiveCurves h)
  (surj' : ∀ y, Function.Surjective (mfderiv 𝓘(ℂ,Z) 𝓘(ℂ,F) h y))
  (dim' : 1 = Module.finrank ℂ Z - Module.finrank ℂ F)

omit [T2Space X] [T2Space Y] [FiniteDimensional ℂ D] [FiniteDimensional ℂ Z]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,Z) 1 Y] in
theorem pullLine_square {V : Opens S} (L : Cech.Cocycle (unitCoeff D X) (preOpen q.hf V)) :
    lineClasses Z (preOpen q.hh (along g q.hg V))
      (Cech.cl (pullLine he (W := preOpen q.hh (along g q.hg V)) (fun _ h => q.over h) L)) =
      q.pullOne (unitCoeff_pull D Z he) V (lineClasses D _ (Cech.cl L)) := by
  change _ = q.pullOne _ _ (GeometricLeray.comparison (unitCompare D) (Cech.cl L))
  rw [comparison_rep _ L (freeLift L) (freeLift_diff L)]
  exact pullLine_class _ _ L (q.pullCode (unitCoeff_pull D Z he)
    (encode (unitCompare D) L (freeLift L) (freeLift_diff L))) (fun _ _ => rfl)

end ScalarHiggs
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open scoped TensorProduct
open LocalSheaf
open Flat RelativeDifferential
namespace ScalarHiggs

open MovingData
variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)


variable {U V W : Opens S}

/-- The transition data of a line bundle on the inverse image of an open. -/
abbrev Line (V : Opens S) := Cech.Cocycle (unitCoeff D X) (preOpen hf.continuous V)

def underlying {V : Opens S} (L : Line hf V) :=
  classModuloBase hf.continuous (unitCoeff_pull E D hf) V (lineClasses D _ (Cech.cl L))

def DegreeZero {V : Opens S} (L : Line hf V) :=
  GoodBaseClass hf.continuous (unitCoeff_pull E D hf)
    (degreeZeroAt D hf.continuous) V (underlying hf L)

abbrev Stalk (s : S) :=
  ↥(hodgeKernel E D hf (productsOfCurve family) s) ×
    baseQuotientGerm hf.continuous (unitCoeff_pull E D hf) s

/-- Record both coordinates of a representative. The criterion
`germ_eq_iff` below checks the equivalence relation on representatives. -/
def atPoint (L : Line hf V) (w : Field E f L) (s : ↥V) : Stalk hf family s.val :=
  ((periodsEquiv hf family surj dim V (scalar E f L w)).val s,
    baseOpenGerm hf.continuous (unitCoeff_pull E D hf) V (underlying hf L) s.property)

/-- Associated sheaf of relative Higgs classes. A section must have
actual transition cocycles and holomorphic fields locally, with every
local line bundle of degree zero on every fiber over its domain. -/
abbrev HiggsSections (V : Opens S) := {a : ∀ t : ↥V, Stalk hf family t.val //
  ∀ s : ↥V, ∃ (W : Opens S) (_ : s.val ∈ W) (L : Line hf W) (_ : DegreeZero hf L)
      (w : Field E f L), ∀ (t : ↥V) (ht : t.val ∈ W),
        a t = atPoint hf family surj dim L w ⟨t.val,ht⟩}

def restrictHiggs (i : U ≤ V) (u : HiggsSections hf family surj dim V) :
    HiggsSections hf family surj dim U := by
  refine ⟨fun s => u.val ⟨s.val,i s.property⟩,fun s => ?_⟩
  obtain ⟨W,hw,L,hL,w,he⟩ := u.property ⟨s.val,i s.property⟩
  exact ⟨W,hw,L,hL,w,fun t ht => he ⟨t.val,i t.property⟩ ht⟩

def represented (L : Line hf V) (hL : DegreeZero hf L) (w : Field E f L) :
    HiggsSections hf family surj dim V :=
  ⟨atPoint hf family surj dim L w,fun s => ⟨V,s.property,L,hL,w,fun _ _ => rfl⟩⟩

omit [T2Space X] [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S] in
theorem underlying_surjective (V : Opens S) : Function.Surjective (underlying hf (V := V)) := by
  intro u
  obtain ⟨x,rfl⟩ := Quotient.exists_rep u
  obtain ⟨y,rfl⟩ := (lineClasses D _).surjective x
  refine Quot.inductionOn y ?_
  intro L
  exact ⟨L,rfl⟩

def fieldPart (u : HiggsSections hf family surj dim V) : periodModule hf family V := by
  refine ⟨fun s => (u.val s).1, fun s => ?_⟩
  obtain ⟨W,hw,L,_,w,he⟩ := u.property s
  obtain ⟨v,hv,h⟩ := (periodsEquiv hf family surj dim W (scalar E f L w)).property ⟨s.val,hw⟩
  refine ⟨v,hv,?_⟩
  filter_upwards [W.isOpen.eventually_mem hw,h] with t ht ht' using
    fun hV => (congrArg Prod.fst (he ⟨t,hV⟩ ht)).trans (ht' ht)

def forget (u : HiggsSections hf family surj dim V) :
    RelativePicardClasses D family E hf V := by
  refine ⟨fun s => (u.val s).2,fun s => ?_⟩
  obtain ⟨W,hw,L,hL,w,he⟩ := u.property s
  exact ⟨W,hw,underlying hf L,hL,fun t ht => congrArg Prod.snd (he t ht)⟩

/-- The reconstruction uses the given Picard representative only
locally. No global line bundle representing its class is chosen. -/
def attach (a : periodModule hf family V) (b : RelativePicardClasses D family E hf V) :
    HiggsSections hf family surj dim V := by
  refine ⟨fun t => (a.val t,b.val t),fun s => ?_⟩
  obtain ⟨W,hw,p,hp,he⟩ := b.property s
  let B := W ⊓ V
  have i : B ≤ W := inf_le_left
  have j : B ≤ V := inf_le_right
  let c := baseQuotientRes hf.continuous (unitCoeff_pull E D hf) i p
  obtain ⟨L,hL⟩ := underlying_surjective hf B c
  have h₀ : DegreeZero hf L := by
    unfold DegreeZero
    rw [hL]
    exact goodBaseClass_res hf.continuous (unitCoeff_pull E D hf)
      (degreeZeroAt D hf.continuous) i hp
  let w := (scalar E f L).symm
    ((periodsEquiv hf family surj dim B).symm (resPeriods hf family j a))
  refine ⟨B,⟨hw,s.property⟩,L,h₀,w,fun t ht => Prod.ext ?_ ?_⟩
  · simp only [atPoint,w,Equiv.apply_symm_apply]
    rfl
  · change b.val t = baseOpenGerm hf.continuous _ B (underlying hf L) ht
    rw [hL,he t (i ht)]
    exact Quot.sound ⟨i,rfl⟩

def decomposeRelative (V : Opens S) : HiggsSections hf family surj dim V ≃
    periodModule hf family V × RelativePicardClasses D family E hf V where
  toFun u := (fieldPart hf family surj dim u,forget hf family surj dim u)
  invFun a := attach hf family surj dim a.1 a.2
  left_inv _ := rfl
  right_inv _ := rfl

variable [RegularSpace X]

def decompose (V : Opens S) : HiggsSections hf family surj dim V ≃
    periodModule hf family V × PicSections D family V :=
  (decomposeRelative hf family surj dim V).trans
    (Equiv.prodCongr (Equiv.refl _) (picardEquiv D family E hf V))

omit [T2Space X] in
theorem decompose_res (i : U ≤ V) (u : HiggsSections hf family surj dim V) :
    decompose hf family surj dim U (restrictHiggs hf family surj dim i u) =
      (resPeriods hf family i (decompose hf family surj dim V u).1,
      abSectionsWithRes hf.continuous (degreeZeroGroup D family) i
        (decompose hf family surj dim V u).2) := rfl

def lifts (b : RelativePicardClasses D family E hf V) :
    {u : HiggsSections hf family surj dim V // forget hf family surj dim u = b} ≃
    ↥(periodModule hf family V) where
  toFun u := fieldPart hf family surj dim u.val
  invFun a := ⟨attach hf family surj dim a b,rfl⟩
  left_inv u := by
    apply Subtype.ext
    exact congrArg (attach hf family surj dim (fieldPart hf family surj dim u.val)) u.property.symm
  right_inv _ := rfl

end ScalarHiggs
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
