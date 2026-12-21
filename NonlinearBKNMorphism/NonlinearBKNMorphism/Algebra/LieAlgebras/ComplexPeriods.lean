import NonlinearBKNMorphism.Algebra.LieAlgebras.RealCoverCharts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.GroupTheory.OrderOfElement

/-!
Li–Sheng, Associated bundles, Definition 2.34.
The compact covering construction uses the imaginary axes of the
additive complex center. This file compares its real period group with
the finite subgroup left after exponentiating the center.
-/

noncomputable section
open Set Filter Topology TopologicalSpace

namespace ComplexFiberBundle.Algebra.LieAlgebras.Reductive

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {r : ℕ}

def imaginary (x : Fin r → ℝ) (j : Fin r) : ℂ := (x j : ℂ) * Complex.I

def expVector (z : Fin r → ℂ) (j : Fin r) : ℂˣ :=
  Units.mk0 (Complex.exp (z j)) (Complex.exp_ne_zero _)

theorem imaginary_zero (r : ℕ) : imaginary (0 : Fin r → ℝ) = 0 := by
  funext j
  simp only [imaginary,Pi.zero_apply,Complex.ofReal_zero,zero_mul]

theorem imaginary_add (x y : Fin r → ℝ) : imaginary (x + y) = imaginary x + imaginary y := by
  funext j
  simp only [imaginary,Pi.add_apply,Complex.ofReal_add,add_mul]

theorem imaginary_re (x : Fin r → ℝ) (j : Fin r) :
    (imaginary x j).re = 0 := by
  simp only [imaginary,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero]

theorem imaginary_im (x : Fin r → ℝ) (j : Fin r) :
    (imaginary x j).im = x j := by
  simp only [imaginary,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,zero_add]

theorem imaginary_of_re_zero (z : Fin r → ℂ) (hz : ∀ j, (z j).re = 0) :
    ∃ x : Fin r → ℝ, imaginary x = z := by
  let x := fun j => (z j).im
  refine ⟨x,funext fun j => Complex.ext ?_ ?_⟩
  · exact (imaginary_re x j).trans (hz j).symm
  · exact imaginary_im x j

theorem expVector_zero (r : ℕ) : expVector (0 : Fin r → ℂ) = 1 := by
  funext j
  apply Units.ext
  change Complex.exp 0 = 1
  exact Complex.exp_zero

theorem expVector_add (x y : Fin r → ℂ) : expVector (x + y) = expVector x * expVector y := by
  funext j
  apply Units.ext
  exact Complex.exp_add (x j) (y j)

def expPoint {S : Type*} (x : (Fin r → ℂ) × S) : (Fin r → ℂˣ) × S :=
  (expVector x.1,x.2)

def logPoint {S : Type*} (x : (Fin r → ℂˣ) × S) : (Fin r → ℂ) × S :=
  (fun j => Complex.log (x.1 j).val,x.2)

theorem exp_logPoint {S : Type*} (x : (Fin r → ℂˣ) × S) :
    expPoint (logPoint x) = x := by
  apply Prod.ext
  · funext j
    apply Units.ext
    exact Complex.exp_log (x.1 j).ne_zero
  · rfl

theorem expPoint_zero (r : ℕ) (S : Type*) [One S] :
    expPoint ((0 : Fin r → ℂ),(1 : S)) = 1 :=
  Prod.ext (expVector_zero r) rfl

theorem expPoint_mul {S : Type*} [Mul S] (x y : Fin r → ℂ) (s t : S) :
    expPoint (x + y,s * t) = expPoint (x,s) * expPoint (y,t) :=
  Prod.ext (expVector_add x y) rfl

def realPoint {S : Type*} [Group S] (P : Subgroup S)
    (a : (Fin r → ℝ) × P) : (Fin r → ℂ) × S := (imaginary a.1,a.2.val)

theorem continuous_realPoint (r : ℕ) {S : Type*} [Group S] [TopologicalSpace S]
    (P : Subgroup S) : Continuous (realPoint (r := r) P) := by
  have h : Continuous (fun a : (Fin r → ℝ) × P => imaginary a.1) := by
    apply continuous_pi
    intro j
    exact (Complex.continuous_ofReal.comp
      ((continuous_apply j).comp continuous_fst)).mul continuous_const
  exact h.prodMk (continuous_subtype_val.comp continuous_snd)

theorem realPoint_injective {S : Type*} [Group S] (P : Subgroup S) :
    Function.Injective (realPoint (r := r) P) := by
  intro x y h
  apply Prod.ext
  · funext j
    have e := congrArg (fun z : (Fin r → ℂ) × S => (z.1 j).im) h
    exact (imaginary_im x.1 j).symm.trans (e.trans (imaginary_im y.1 j))
  · exact Subtype.ext (congrArg Prod.snd h)

/-- The group law on an additive central factor and a multiplicative factor. -/
def ProductLaw {A S G : Type*} [Add A] [Mul S] [Mul G] (f : A × S → G) : Prop :=
  ∀ x y s t, f (x + y,s * t) = f (x,s) * f (y,t)

theorem product_inv {A S G : Type*} [AddGroup A] [Group S] [Group G]
    (f : A × S → G) (e : f (0,1) = 1) (m : ProductLaw f) (x : A) (s : S) :
    f (-x,s⁻¹) = (f (x,s))⁻¹ := by
  have h := m (-x) x (s⁻¹) s
  rw [neg_add_cancel,inv_mul_cancel,e] at h
  calc
    f (-x,s⁻¹) = f (-x,s⁻¹) * f (x,s) * (f (x,s))⁻¹ := by
      rw [mul_assoc,mul_inv_cancel,mul_one]
    _ = (f (x,s))⁻¹ := by rw [← h,one_mul]

/-- The real central coordinates are angles on the product of circles. -/
def Angular {P K : Type*} (p : (Fin r → ℝ) × P → K) : Prop :=
  ∀ (x y : Fin r → ℝ) (a : P), expVector (imaginary x) = expVector (imaginary y) →
    p (x,a) = p (y,a)

private def angleBox (r : ℕ) : Set (Fin r → ℝ) :=
  Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi)

private def window (r : ℕ) (P : Type*) : Set ((Fin r → ℝ) × P) :=
  angleBox r ×ˢ (Set.univ : Set P)

private theorem compactWindow (r : ℕ) (P : Type*) [TopologicalSpace P] [CompactSpace P] :
    IsCompact (window r P) := by
  have h : IsCompact (angleBox r) := isCompact_Icc
  exact h.prod isCompact_univ

private theorem angleRepresentative (x : Fin r → ℝ) :
    ∃ t ∈ angleBox r, expVector (imaginary t) = expVector (imaginary x) := by
  let w := fun j => Complex.exp (imaginary x j)
  let t := fun j => Complex.arg (w j)
  refine ⟨t,⟨?_,?_⟩,?_⟩
  · intro j
    exact (Complex.neg_pi_lt_arg (w j)).le
  · intro j
    exact Complex.arg_le_pi (w j)
  · funext j
    apply Units.ext
    have hw : ‖w j‖ = 1 := by
      dsimp only [w]
      rw [Complex.norm_exp,imaginary_re,Real.exp_zero]
    have h : imaginary t j = Complex.log (w j) := by
      apply Complex.ext
      · rw [imaginary_re,Complex.log_re,hw,Real.log_one]
      · exact (imaginary_im t j).trans (Complex.log_im (w j)).symm
    change Complex.exp (imaginary t j) = w j
    rw [h]
    exact Complex.exp_log (Complex.exp_ne_zero _)

theorem compactRepresentatives {P K : Type*} [TopologicalSpace P] [CompactSpace P]
    (p : (Fin r → ℝ) × P → K) (per : Angular p) (onto : Function.Surjective p) :
    ∃ D : Set ((Fin r → ℝ) × P), IsCompact D ∧ ∀ k, ∃ a ∈ D, p a = k := by
  refine ⟨window r P,compactWindow r P,?_⟩
  intro k
  obtain ⟨⟨x,a⟩,he⟩ := onto k
  obtain ⟨t,ht,et⟩ := angleRepresentative x
  exact ⟨(t,a),⟨ht,mem_univ _⟩,(per t x a et).trans he⟩

private theorem finiteWindowKernel {P K : Type*} [TopologicalSpace P] [CompactSpace P]
    [One K] [TopologicalSpace K] [T2Space K]
    (p : (Fin r → ℝ) × P → K) (hp : Continuous p) (loc : HasSheets p) :
    (window r P ∩ p ⁻¹' {1}).Finite := by
  classical
  let D := window r P ∩ p ⁻¹' {1}
  have hc : IsCompact D := (compactWindow r P).inter_right (isClosed_singleton.preimage hp)
  let U := fun x : D => Classical.choose (loc x.val)
  have hu (x : D) : IsOpen (U x) ∧ x.val ∈ U x ∧ Set.InjOn p (U x) :=
    Classical.choose_spec (loc x.val)
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U (fun x => (hu x).1) (by
    intro a ha
    exact Set.mem_iUnion.mpr ⟨⟨a,ha⟩,(hu ⟨a,ha⟩).2.1⟩)
  refine (t.finite_toSet.image (fun x : D => x.val)).subset ?_
  intro a ha
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp (ht ha)
  obtain ⟨hbt,hab⟩ := Set.mem_iUnion.mp hb
  refine ⟨b,hbt,(hu b).2.2 (hu b).2.1 hab ?_⟩
  exact (show p b.val = 1 from b.property.2).trans (show p a = 1 from ha.2).symm

/-- The period group inside the complexified covering is the image of
the kernel of the real covering. -/
def complexPeriods {S K : Type*} [Group S] [One K] (P : Subgroup S)
    (p : (Fin r → ℝ) × P → K) : Set ((Fin r → ℂ) × S) :=
  realPoint P '' {a | p a = 1}

/-- Finite-order central elements of the complex product lie in its
compact real form. The torus assertion follows by taking norms. -/
theorem periodsAreReal {S G : Type*} [Group S] [Group G]
    (P : Subgroup S) (hc : Subgroup.center S ≤ P)
    (q : (Fin r → ℂˣ) × S →* G)
    (fin : (q.ker : Set ((Fin r → ℂˣ) × S)).Finite)
    (cent : q.ker ≤ Subgroup.center ((Fin r → ℂˣ) × S))
    (z : (Fin r → ℂ) × S) (hz : q (expPoint z) = 1) :
    ∃ a : (Fin r → ℝ) × P, realPoint P a = z := by
  classical
  letI : Fintype q.ker := fin.fintype
  let k : q.ker := ⟨expPoint z,hz⟩
  have hs : z.2 ∈ P := by
    apply hc
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact congrArg Prod.snd (Subgroup.mem_center_iff.mp (cent k.property) (1,y))
  have hre (j : Fin r) : (z.1 j).re = 0 := by
    let f : q.ker →* ℂ := {
      toFun := fun a => (a.val.1 j).val
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    have h := congrArg f (pow_orderOf_eq_one k)
    rw [map_pow,map_one] at h
    change Complex.exp (z.1 j) ^ orderOf k = 1 at h
    have hn := congrArg (fun w : ℂ => ‖w‖) h
    simp only [norm_pow,Complex.norm_exp,norm_one,← Real.exp_nat_mul,Real.exp_eq_one_iff] at hn
    exact (mul_eq_zero.mp hn).resolve_left (Nat.cast_ne_zero.mpr (orderOf_pos k).ne')
  obtain ⟨x,hx⟩ := imaginary_of_re_zero z.1 hre
  exact ⟨(x,⟨z.2,hs⟩),Prod.ext hx rfl⟩

private theorem descendProduct {S K G : Type*} [Group S] [One K] [Group G]
    (P : Subgroup S) (p : (Fin r → ℝ) × P → K)
    (p₀ : p (0,1) = 1) (per : Angular p)
    (F : (Fin r → ℂ) × S → G) (F₀ : F (0,1) = 1) (mul : ProductLaw F)
    (ker : ∀ z, F z = 1 ↔ z ∈ complexPeriods P p) :
    ∃ q : (Fin r → ℂˣ) × S →* G, ∀ z, q (expPoint z) = F z := by
  have kill (z : Fin r → ℂ) (hz : expVector z = 1) : F (z,1) = 1 := by
    have hre (j : Fin r) : (z j).re = 0 := by
      have h : Complex.exp (z j) = 1 := congrArg Units.val (congrFun hz j)
      have hn := congrArg (fun w : ℂ => ‖w‖) h
      simp only [Complex.norm_exp,norm_one,Real.exp_eq_one_iff] at hn
      exact hn
    obtain ⟨x,hx⟩ := imaginary_of_re_zero z hre
    have he : expVector (imaginary x) = expVector (imaginary (0 : Fin r → ℝ)) := by
      rw [hx,hz,imaginary_zero,expVector_zero]
    exact (ker (z,1)).mpr ⟨(x,1),(per x 0 1 he).trans p₀,Prod.ext hx rfl⟩
  have respect (a b : (Fin r → ℂ) × S) (e : expPoint a = expPoint b) : F a = F b := by
    rcases a with ⟨x,s⟩
    rcases b with ⟨y,t⟩
    have he : expVector x = expVector y := congrArg Prod.fst e
    have hs : s = t := congrArg Prod.snd e
    subst t
    have hk : expVector (x - y) = 1 := by
      have h := expVector_add (x - y) y
      rw [sub_add_cancel,he] at h
      exact mul_right_cancel (h.symm.trans (one_mul _).symm)
    have h := mul (x - y) y 1 s
    rw [sub_add_cancel,one_mul,kill _ hk,one_mul] at h
    exact h
  let g := fun x : (Fin r → ℂˣ) × S => F (logPoint x)
  have hg (x : (Fin r → ℂ) × S) : g (expPoint x) = F x :=
    respect _ _ (exp_logPoint _)
  have g₀ : g 1 = 1 :=
    (congrArg g (expPoint_zero r S).symm).trans ((hg _).trans F₀)
  have gm (x y : (Fin r → ℂˣ) × S) : g (x * y) = g x * g y := by
    let a := logPoint x
    let b := logPoint y
    have e : expPoint (a.1 + b.1,a.2 * b.2) = x * y := by
      calc
        expPoint (a.1 + b.1,a.2 * b.2) = expPoint a * expPoint b :=
          expPoint_mul _ _ _ _
        _ = x * y := by
          rw [show expPoint a = x from exp_logPoint x,
              show expPoint b = y from exp_logPoint y]
    calc
      g (x * y) = g (expPoint (a.1 + b.1,a.2 * b.2)) := congrArg g e.symm
      _ = F (a.1 + b.1,a.2 * b.2) := hg _
      _ = F a * F b := mul _ _ _ _
      _ = g x * g y := rfl
  exact ⟨{ toFun := g, map_one' := g₀, map_mul' := gm },hg⟩

private theorem kernelCentral {S G : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [T2Space S] [ConnectedSpace S] [Group G]
    (q : (Fin r → ℂˣ) × S →* G)
    (loc : HasSheets (fun z => q (expPoint z))) :
    q.ker ≤ Subgroup.center ((Fin r → ℂˣ) × S) := by
  rintro ⟨t,s⟩ h
  have hk : q (t,s) = 1 := h
  let v := (logPoint (t,s)).1
  have hv : expVector v = t := congrArg Prod.fst (exp_logPoint (t,s))
  let f : S → (Fin r → ℂ) × S := fun y => (v,y * s * y⁻¹)
  have cf : Continuous f :=
    continuous_const.prodMk ((continuous_id.mul continuous_const).mul continuous_id.inv)
  have eq (y : S) : q (expPoint (f y)) = 1 := by
    have e : expPoint (f y) = ((1,y) : (Fin r → ℂˣ) × S) * (t,s) * (1,y)⁻¹ := by
      apply Prod.ext
      · change expVector v = 1 * t * 1⁻¹
        rw [hv,one_mul,inv_one,mul_one]
      · rfl
    rw [e,map_mul,map_mul,hk,mul_one,map_inv,mul_inv_cancel]
  let W := {y : S | f y = f 1}
  have ho : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    obtain ⟨U,hU,hu,hi⟩ := loc (f 1)
    have hf : a ∈ f ⁻¹' U := by
      change f a ∈ U
      rw [show f a = f 1 from ha]
      exact hu
    refine Filter.mem_of_superset ((hU.preimage cf).mem_nhds hf) ?_
    intro b hb
    exact hi hb hu ((eq b).trans (eq 1).symm)
  have hc : IsClosed W := isClosed_eq cf continuous_const
  have cl : IsClopen W := by constructor <;> assumption
  have all : W = univ := cl.eq_univ ⟨1,rfl⟩
  have atOne : f 1 = (v,s) := by
    change (v,1 * s * (1 : S)⁻¹) = (v,s)
    rw [one_mul,inv_one,mul_one]
  apply Subgroup.mem_center_iff.mpr
  intro g
  have hg : g.2 ∈ W := by rw [all]; exact mem_univ _
  have he : f g.2 = f 1 := hg
  have hy : g.2 * s * g.2⁻¹ = s := congrArg Prod.snd (he.trans atOne)
  refine Prod.ext (mul_comm _ _) ?_
  change g.2 * s = s * g.2
  calc
    g.2 * s = g.2 * s * g.2⁻¹ * g.2 := by rw [mul_assoc,inv_mul_cancel,mul_one]
    _ = s * g.2 := by rw [hy]

/-- Passing from additive central coordinates to the complex torus
turns the real period group into a finite central kernel. -/
theorem coverOfPeriods {S K G : Type*} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [T2Space S] [ConnectedSpace S]
    [Group K] [TopologicalSpace K] [T2Space K] [Group G]
    (P : Subgroup S) [CompactSpace P] (p : (Fin r → ℝ) × P → K)
    (p₀ : p (0,1) = 1) (per : Angular p) (hp : Continuous p) (lp : HasSheets p)
    (F : (Fin r → ℂ) × S → G) (F₀ : F (0,1) = 1) (mul : ProductLaw F)
    (ker : ∀ z, F z = 1 ↔ z ∈ complexPeriods P p) (lf : HasSheets F) :
    ∃ q : (Fin r → ℂˣ) × S →* G,
      (q.ker : Set ((Fin r → ℂˣ) × S)).Finite ∧
      q.ker ≤ Subgroup.center ((Fin r → ℂˣ) × S) ∧
      (fun z => q (expPoint z)) = F := by
  obtain ⟨q,hq⟩ := descendProduct P p p₀ per F F₀ mul ker
  have ef : (fun z => q (expPoint z)) = F := funext hq
  have hc : q.ker ≤ Subgroup.center ((Fin r → ℂˣ) × S) := by
    apply kernelCentral q
    rw [ef]
    exact lf
  refine ⟨q,?_,hc,ef⟩
  let g := fun a : (Fin r → ℝ) × P => expPoint (realPoint P a)
  refine ((finiteWindowKernel p hp lp).image g).subset ?_
  intro b hb
  have hx : F (logPoint b) = 1 :=
    (hq _).symm.trans ((congrArg q (exp_logPoint b)).trans (show q b = 1 from hb))
  obtain ⟨⟨x,a⟩,he,ha⟩ := (ker _).mp hx
  obtain ⟨t,ht,et⟩ := angleRepresentative x
  refine ⟨(t,a),⟨⟨ht,mem_univ _⟩,?_⟩,?_⟩
  · change p (t,a) = 1
    exact (per t x a et).trans (show p (x,a) = 1 from he)
  · have eg : g (t,a) = g (x,a) := Prod.ext et rfl
    exact eg.trans ((congrArg expPoint ha).trans (exp_logPoint b))

/-- Descent of a homomorphism through a specified surjection. -/
theorem descendHom {A K H : Type*} [Group A] [Group K] [Group H]
    (p : A →* K) (onto : Function.Surjective p) (f : A →* H)
    (kill : ∀ a, p a = 1 → f a = 1) :
    ∃ g : K →* H, ∀ a, g (p a) = f a := by
  classical
  let b := fun y => Classical.choose (onto y)
  have pb (y : K) : p (b y) = y := Classical.choose_spec (onto y)
  have same (a c : A) (e : p a = p c) : f a = f c := by
    have h := kill (a⁻¹ * c) (by rw [map_mul,map_inv,e,inv_mul_cancel])
    rw [map_mul,map_inv] at h
    exact (inv_mul_eq_one.mp h)
  let g := fun y => f (b y)
  have hg (a : A) : g (p a) = f a := same _ _ (pb _)
  have h₁ : g 1 = 1 := (congrArg g (map_one p).symm).trans ((hg 1).trans (map_one f))
  have hm (x y : K) : g (x*y) = g x * g y := by
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨c,rfl⟩ := onto y
    rw [← map_mul,hg,hg,hg,map_mul]
  exact ⟨{ toFun := g, map_one' := h₁, map_mul' := hm },hg⟩

theorem sheetsOfKernel {A H : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [Group H] (f : A →* H)
    (h : ∀ᶠ z in 𝓝 (1 : A), f z = 1 → z = 1) : HasSheets f := by
  intro a
  let d := fun z : A × A => z.1⁻¹ * z.2
  have cd : Continuous d := continuous_fst.inv.mul continuous_snd
  have t : Tendsto d (𝓝 (a,a)) (𝓝 (1 : A)) := by
    have h₀ : d (a,a) = 1 := inv_mul_cancel a
    rw [← h₀]
    exact cd.tendsto _
  have he := t.eventually h
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨W,hw,ho,ha⟩ := mem_nhds_iff.mp (inter_mem hU hV)
  refine ⟨W,ho,ha,?_⟩
  intro b hb c hc eq
  have z : f (b⁻¹*c) = 1 → b⁻¹*c = 1 := hsub (show (b,c) ∈ U ×ˢ V from
    ⟨(hw hb).1,(hw hc).2⟩)
  exact inv_mul_eq_one.mp (z (by rw [map_mul,map_inv,eq,inv_mul_cancel]))

theorem finiteKernelSheets {A H : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [T2Space A] [Group H] (f : A →* H)
    (fin : (f.ker : Set A).Finite) : HasSheets f := by
  apply sheetsOfKernel f
  have hf : ((f.ker : Set A) \ {1}).Finite := fin.subset (fun _ hx => hx.1)
  have h₁ : (1 : A) ∉ ((f.ker : Set A) \ {1}) := fun h => h.2 rfl
  filter_upwards [hf.isClosed.isOpen_compl.mem_nhds h₁] with x hx
  intro he
  by_contra hn
  exact hx ⟨he,hn⟩

theorem composeSheets {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {p : A → B} {q : B → C} (hp : Continuous p) (sp : HasSheets p) (sq : HasSheets q) :
    HasSheets (q ∘ p) := by
  intro a
  obtain ⟨U,hU,ha,hi⟩ := sp a
  obtain ⟨V,hV,hb,hj⟩ := sq (p a)
  refine ⟨U ∩ p ⁻¹' V,hU.inter (hV.preimage hp),⟨ha,hb⟩,?_⟩
  intro b hb' c hc' he
  exact hi hb'.1 hc'.1 (hj hb'.2 hc'.2 he)

/-- The angular product written as a multiplicative group. -/
abbrev AngularGroup (𝕜 : Type*) (r : ℕ) (S : Type*) := Multiplicative (Fin r → 𝕜) × S

def exponentialHom (r : ℕ) (S : Type*) [Group S] :
    AngularGroup ℂ r S →* (Fin r → ℂˣ) × S where
  toFun z := expPoint (r := r) (z.1.toAdd,z.2)
  map_one' := expPoint_zero r S
  map_mul' x y := expPoint_mul x.1.toAdd y.1.toAdd x.2 y.2

def realAngularHom (r : ℕ) {S : Type*} [Group S] (P : Subgroup S) :
    AngularGroup ℝ r P →* (Fin r → ℂˣ) × S where
  toFun z := expPoint (realPoint P (z.1.toAdd,z.2))
  map_one' := by
    change expPoint (imaginary (0 : Fin r → ℝ),(1 : S)) = 1
    rw [imaginary_zero,expPoint_zero]
  map_mul' x y := by
    change expPoint (imaginary (x.1.toAdd + y.1.toAdd),x.2.val * y.2.val) = _
    rw [imaginary_add]
    exact expPoint_mul _ _ _ _

theorem unitPoint {S : Type*} [Group S] (P : Subgroup S)
    (z : (Fin r → ℂˣ) × S) (hz : ∀ i, ‖(z.1 i : ℂ)‖ = 1) (hs : z.2 ∈ P) :
    ∃ a : (Fin r → ℝ) × P, expPoint (realPoint P a) = z := by
  have h (j : Fin r) : ((logPoint z).1 j).re = 0 := by
    change (Complex.log (z.1 j : ℂ)).re = 0
    rw [Complex.log_re,hz,Real.log_one]
  obtain ⟨x,hx⟩ := imaginary_of_re_zero _ h
  exact ⟨(x,⟨z.2,hs⟩),(congrArg expPoint (show realPoint P (x,⟨z.2,hs⟩) = logPoint z
    from Prod.ext hx rfl)).trans (exp_logPoint z)⟩

theorem exponentialProperties (r : ℕ) (S : Type*) [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] :
    Continuous (exponentialHom r S) ∧ IsOpenMap (exponentialHom r S) ∧
      Function.Surjective (exponentialHom r S) ∧ HasSheets (exponentialHom r S) := by
  let A := AngularGroup ℂ r S
  let D := (Fin r → ℂˣ) × S
  let e := exponentialHom r S
  let b : D → A := fun z => (Multiplicative.ofAdd (logPoint z).1,z.2)
  have eb (z : D) : e (b z) = z := exp_logPoint z
  have be : b 1 = 1 := by
    apply Prod.ext
    · change (fun j : Fin r => Complex.log (1 : ℂ)) = 0
      exact funext fun _ => Complex.log_one
    · rfl
  have ce : Continuous e := by
    have h : Continuous (fun z : (Fin r → ℂ) × S => expVector z.1) := by
      apply continuous_pi
      intro j
      have hc : Continuous (fun z : (Fin r → ℂ) × S => Complex.exp (z.1 j)) :=
        Complex.continuous_exp.comp ((continuous_apply j).comp continuous_fst)
      apply Units.continuous_iff.mpr
      refine ⟨hc,?_⟩
      change Continuous (fun z : (Fin r → ℂ) × S => (Complex.exp (z.1 j))⁻¹)
      exact hc.inv₀ (fun _ => Complex.exp_ne_zero _)
    exact h.prodMk continuous_snd
  have cb : ContinuousAt b 1 := by
    have h : ContinuousAt (fun z : D => (logPoint z).1) 1 := by
      apply continuousAt_pi.mpr
      intro j
      have hu : Continuous (fun z : D => (z.1 j : ℂ)) :=
        Units.continuous_val.comp ((continuous_apply j).comp continuous_fst)
      have hl : ContinuousAt Complex.log (1 : ℂ) :=
        (Complex.hasDerivAt_log (by simp [Complex.slitPlane] : (1 : ℂ) ∈ Complex.slitPlane)).continuousAt
      have ht : Tendsto (fun z : D => (z.1 j : ℂ)) (𝓝 1) (𝓝 (1 : ℂ)) :=
        hu.continuousAt
      exact hl.tendsto.comp ht
    exact h.prodMk continuousAt_snd
  have opn : IsOpenMap e := by
    intro U hU
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨a,ha,rfl⟩
    let g := fun y : D => (e a)⁻¹ * y
    have tg : Tendsto g (𝓝 (e a)) (𝓝 1) := by
      have cg : Continuous g := continuous_const.mul continuous_id
      have hg : g (e a) = 1 := inv_mul_cancel _
      rw [← hg]
      exact cg.tendsto (e a)
    have tb : Tendsto (fun y => b (g y)) (𝓝 (e a)) (𝓝 1) := by
      rw [← be]
      exact cb.tendsto.comp tg
    have t : Tendsto (fun y => a * b (g y)) (𝓝 (e a)) (𝓝 a) := by
      simpa only [mul_one] using (tendsto_const_nhds (x := a)).mul tb
    filter_upwards [t (hU.mem_nhds ha)] with z hz
    refine ⟨a * b (g z),hz,?_⟩
    rw [map_mul,eb]
    simp only [g,← mul_assoc,mul_inv_cancel,one_mul]
  have hl : ∀ᶠ z : ℂ in 𝓝 0, Complex.log (Complex.exp z) = z := by
    have ti : Tendsto Complex.im (𝓝 (0 : ℂ)) (𝓝 (0 : ℝ)) := by
      simpa only [Complex.zero_im] using Complex.continuous_im.tendsto (0 : ℂ)
    have h₁ : ∀ᶠ z : ℂ in 𝓝 0, -Real.pi < z.im :=
      ti (Ioi_mem_nhds (neg_lt_zero.mpr Real.pi_pos))
    have h₂ : ∀ᶠ z : ℂ in 𝓝 0, z.im < Real.pi :=
      ti (Iio_mem_nhds Real.pi_pos)
    exact (h₁.and h₂).mono fun z hz => Complex.log_exp hz.1 hz.2.le
  have hlift : ∀ᶠ z : A in 𝓝 1, b (e z) = z := by
    have h : ∀ᶠ z : (Fin r → ℂ) × S in 𝓝 (0,1),
        ∀ j, Complex.log (Complex.exp (z.1 j)) = z.1 j := by
      apply Filter.eventually_all.mpr
      intro j
      exact (((continuous_apply j).comp continuous_fst).tendsto
        ((0 : Fin r → ℂ),(1 : S))).eventually hl
    exact h.mono fun z hz => Prod.ext (funext hz) rfl
  refine ⟨ce,opn,fun z => ⟨b z,eb z⟩,sheetsOfKernel e ?_⟩
  filter_upwards [hlift] with z hz
  intro h
  exact hz.symm.trans ((congrArg b h).trans be)

end ComplexFiberBundle.Algebra.LieAlgebras.Reductive
end
