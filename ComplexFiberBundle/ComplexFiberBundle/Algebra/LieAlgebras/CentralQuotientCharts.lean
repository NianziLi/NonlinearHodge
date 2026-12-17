import ComplexFiberBundle.Algebra.LieAlgebras.SemisimpleCoordinates
import Mathlib.Topology.Algebra.Group.Units

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, definition of a
connected complex reductive group and proof of Lemma 3.23.
Finite kernels give local quotient coordinates. The product chart
computes the bracket. Restriction to the zero torus coordinate gives
the genuine subgroup chart and the inclusion differential.
-/

noncomputable section

open Set Filter NormedSpace
open scoped Topology ContDiff

set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieAlgebras.IdentityChart

open MatrixLie

variable {S G H : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem torusChart (A : Type*) [NormedCommRing A] [NormedAlgebra ℂ A]
    [FiniteDimensional ℂ A] :
    ∃ t : IdentityChart Aˣ A, (∀ x, (t.pt x : A) = exp x) ∧
      ∀ x y, t.pt (x+y) = t.pt x * t.pt y := by
  letI : CompleteSpace A := FiniteDimensional.completeSpace ℂ A
  let e : A → Aˣ := fun x =>
    ⟨exp x,exp (-x),expCancel x,by simpa only [neg_neg] using expCancel (-x)⟩
  have he0 : e 0 = 1 := by
    apply Units.ext
    change exp (0 : A) = 1
    rw [exp_zero]
  have hce : Continuous e := by
    rw [Units.continuous_iff]
    exact ⟨expSmooth.continuous,expSmooth.continuous.comp continuous_neg⟩
  have hval : Continuous (fun u : Aˣ => (u : A)) :=
    (Units.continuous_iff.mp (continuous_id : Continuous (id : Aˣ → Aˣ))).1
  obtain ⟨l,h0,hd,hl,hr⟩ := logGerm (A := A)
  have tv : Tendsto (fun u : Aˣ => (u : A)) (𝓝 1) (𝓝 1) := hval.tendsto _
  have tl : Tendsto (fun u : Aˣ => l (u : A)) (𝓝 1) (𝓝 0) := by
    have h := hd.hasFDerivAt.continuousAt.tendsto.comp tv
    rw [h0] at h
    exact h
  have te : Tendsto e (𝓝 0) (𝓝 1) := by
    simpa only [he0] using hce.tendsto 0
  have he : ∀ᶠ u : Aˣ in 𝓝 (1 : Aˣ), e (l (u : A)) = u := by
    filter_upwards [tv.eventually hr] with u hu
    exact Units.ext hu
  let t : IdentityChart Aˣ A := ⟨fun u => l (u : A),e,h0,he0,tl,te,hl,he⟩
  refine ⟨t,fun _ => rfl,?_⟩
  intro x y
  apply Units.ext
  change exp (x+y) = exp x * exp y
  letI := NormedAlgebra.restrictScalars ℚ ℂ A
  exact exp_add_of_commute (show Commute x y from mul_comm x y)

private theorem avoidFinite {X : Type*} [TopologicalSpace X] [T1Space X] [One X]
    (K : Set X) (hK : K.Finite) : ∀ᶠ x in 𝓝 (1 : X), x ∈ K → x = 1 := by
  let B := {x : X | x ∈ K ∧ x ≠ 1}
  have hb : B.Finite := hK.subset (fun _ h => h.1)
  have h1 : (1 : X) ∈ Bᶜ := fun h => h.2 rfl
  filter_upwards [hb.isClosed.isOpen_compl.mem_nhds h1] with x hx hk
  by_contra hn
  exact hx ⟨hk,hn⟩

/-- Construct the inverse germ of a finite quotient by isolating its
kernel and using openness of the quotient homomorphism. -/
theorem finiteQuotientChart [T2Space S] (a : IdentityChart S E)
    (f : S →* G) (hc : Continuous f) (ho : IsOpenMap f) (hk : Finite f.ker) :
    ∃ b : IdentityChart G E, ∀ v, b.pt v = f (a.pt v) := by
  classical
  have hK : (f.ker : Set S).Finite := Set.finite_coe_iff.mp hk
  have ht : Tendsto (fun p : S × S => p.1 * p.2⁻¹) (𝓝 (1 : S × S)) (𝓝 1) := by
    have h : Continuous (fun p : S × S => p.1 * p.2⁻¹) :=
      continuous_fst.mul continuous_snd.inv
    have h' : Tendsto (fun p : S × S => p.1 * p.2⁻¹) (𝓝 (1 : S × S))
        (𝓝 ((1 : S) * (1 : S)⁻¹)) := h.tendsto 1
    rw [mul_inv_cancel] at h'
    exact h'
  have hi : ∀ᶠ p : S × S in 𝓝 (1 : S × S), f p.1 = f p.2 → p.1 = p.2 := by
    filter_upwards [ht.eventually (avoidFinite _ hK)] with p hp he
    have hh : p.1 * p.2⁻¹ = 1 := by
      apply hp
      change f (p.1 * p.2⁻¹) = 1
      rw [map_mul,map_inv,he,mul_inv_cancel]
    calc
      p.1 = p.1 * p.2⁻¹ * p.2 := by rw [mul_assoc,inv_mul_cancel,mul_one]
      _ = p.2 := by rw [hh,one_mul]
  change {p : S × S | f p.1 = f p.2 → p.1 = p.2} ∈ 𝓝 ((1 : S),(1 : S)) at hi
  rw [nhds_prod_eq] at hi
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp hi
  let s : G → S := fun y => if h : ∃ x ∈ U, f x = y then Classical.choose h else 1
  have hl : ∀ᶠ x in 𝓝 (1 : S), s (f x) = x := by
    filter_upwards [hU,hV] with x hx hy
    have he : ∃ z ∈ U, f z = f x := ⟨x,hx,rfl⟩
    have hchoose := Classical.choose_spec he
    have hs : s (f x) = Classical.choose he := by
      simp only [s,dif_pos he]
    rw [hs]
    exact hUV (show (Classical.choose he,x) ∈ U ×ˢ V from ⟨hchoose.1,hy⟩) hchoose.2
  have image (B : Set S) (hB : B ∈ 𝓝 (1 : S)) : f '' B ∈ 𝓝 (1 : G) := by
    obtain ⟨W,hW,hw,h1⟩ := mem_nhds_iff.mp hB
    exact mem_of_superset ((ho _ hw).mem_nhds
      (show (1 : G) ∈ f '' W from ⟨1,h1,map_one f⟩)) (Set.image_mono hW)
  have hr : ∀ᶠ y in 𝓝 (1 : G), f (s y) = y := by
    filter_upwards [image _ hl] with y hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact congrArg f hx
  have ts : Tendsto s (𝓝 1) (𝓝 1) := by
    intro B hB
    change s ⁻¹' B ∈ 𝓝 (1 : G)
    change ∀ᶠ y in 𝓝 (1 : G), s y ∈ B
    filter_upwards [image _ (inter_mem hl hB)] with y hy
    obtain ⟨x,⟨hx,hx'⟩,rfl⟩ := hy
    change s (f x) ∈ B
    rw [show s (f x) = x from hx]
    exact hx'
  have hs1 : s 1 = 1 := by simpa only [map_one] using hl.self_of_nhds
  have tf : Tendsto f (𝓝 1) (𝓝 1) := by
    simpa only [map_one] using hc.tendsto 1
  refine ⟨⟨fun y => a.read (s y),fun v => f (a.pt v),?_,?_,
    a.toZero.comp ts,tf.comp a.toOne,?_,?_⟩,fun _ => rfl⟩
  · simp only [hs1,a.read_one]
  · simp only [a.pt_zero,map_one]
  · filter_upwards [a.toOne.eventually hl,a.read_pt] with v hv hv'
    exact (congrArg a.read hv).trans hv'
  · filter_upwards [ts.eventually a.pt_read,hr] with y hy hy'
    exact (congrArg f hy).trans hy'

/-- Transfer local laws and the bracket when two parametrizations agree
in a common group. This applies to the quotient and to its subgroup. -/
theorem transfer (a : IdentityChart S E) (b : IdentityChart H E)
    (f : S →* G) (i : H →* G) (hi : Function.Injective i)
    (hs : ∀ y, ∃ x, i y = f x)
    (hp : ∀ᶠ v in 𝓝 (0 : E), i (b.pt v) = f (a.pt v))
    (ha : a.Holomorphic) :
    b.Holomorphic ∧ ∀ x y, b.bracket x y = a.bracket x y := by
  have key : ∀ᶠ x in 𝓝 (1 : S), ∀ y, i y = f x → b.read y = a.read x := by
    filter_upwards [a.pt_read,a.toZero.eventually hp,a.toZero.eventually b.read_pt]
      with x h1 h2 h3 y hy
    have he : y = b.pt (a.read x) :=
      hi (hy.trans ((congrArg f h1).symm.trans h2.symm))
    exact (congrArg b.read he).trans h3
  have t1 : Tendsto (fun p : E × E => p.1) (𝓝 0) (𝓝 0) :=
    continuous_fst.tendsto _
  have t2 : Tendsto (fun p : E × E => p.2) (𝓝 0) (𝓝 0) :=
    continuous_snd.tendsto _
  have hm : b.mulC =ᶠ[𝓝 0] a.mulC := by
    filter_upwards [t1.eventually hp,t2.eventually hp,
      (mulOne (a.toOne.comp t1) (a.toOne.comp t2)).eventually key] with p h1 h2 h3
    change b.read (b.pt p.1 * b.pt p.2) = a.read (a.pt p.1 * a.pt p.2)
    apply h3
    change i (b.pt p.1 * b.pt p.2) = f (a.pt p.1 * a.pt p.2)
    rw [map_mul,map_mul]
    exact congrArg₂ (fun x y : G => x * y) h1 h2
  have ti : Tendsto (fun v => (a.pt v)⁻¹) (𝓝 0) (𝓝 1) := by
    simpa only [inv_one] using a.toOne.inv
  have hinv : b.invC =ᶠ[𝓝 0] a.invC := by
    filter_upwards [hp,ti.eventually key] with v hv hk
    change b.read ((b.pt v)⁻¹) = a.read ((a.pt v)⁻¹)
    apply hk
    rw [map_inv,map_inv]
    exact congrArg (fun x : G => x⁻¹) hv
  have hconj (x : S) (y : H) (hy : i y = f x) :
      b.conjugate y =ᶠ[𝓝 0] a.conjugate x := by
    filter_upwards [hp,(conjugateTendsto a x).eventually key] with v hv hk
    change b.read (y * b.pt v * y⁻¹) = a.read (x * a.pt v * x⁻¹)
    apply hk
    rw [map_mul,map_mul,map_mul,map_mul,map_inv,map_inv,hy,hv]
  have hb : b.Holomorphic := by
    refine ⟨ha.mul.congr_of_eventuallyEq hm,ha.inv.congr_of_eventuallyEq hinv,?_⟩
    intro y
    obtain ⟨x,hx⟩ := hs y
    exact (ha.conj x).congr_of_eventuallyEq (hconj x y hx)
  have he : (fun v => b.adjoint (b.pt v)) =ᶠ[𝓝 0] fun v => a.adjoint (a.pt v) := by
    filter_upwards [hp] with v hv
    have hd := ((ha.conj (a.pt v)).differentiableAt (by simp)).hasFDerivAt
    exact (hd.congr_of_eventuallyEq (hconj _ _ hv)).fderiv
  have hd : b.infinitesimal = a.infinitesimal :=
    (((adjointSmooth ha).differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq he).fderiv
  refine ⟨hb,?_⟩
  intro x y
  unfold bracket
  rw [hd]

variable {T : Type*} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

def productChart (t : IdentityChart T A) (c : IdentityChart S E) :
    IdentityChart (T × S) (A × E) where
  read := fun g => (t.read g.1,c.read g.2)
  pt := fun v => (t.pt v.1,c.pt v.2)
  read_one := Prod.ext t.read_one c.read_one
  pt_zero := Prod.ext t.pt_zero c.pt_zero
  toZero := (t.toZero.comp (continuous_fst.tendsto (1 : T × S))).prodMk_nhds
    (c.toZero.comp (continuous_snd.tendsto (1 : T × S)))
  toOne := (t.toOne.comp (continuous_fst.tendsto (0 : A × E))).prodMk_nhds
    (c.toOne.comp (continuous_snd.tendsto (0 : A × E)))
  read_pt := by
    filter_upwards [(continuous_fst.tendsto (0 : A × E)).eventually t.read_pt,
      (continuous_snd.tendsto (0 : A × E)).eventually c.read_pt] with v hv hw
    exact Prod.ext hv hw
  pt_read := by
    filter_upwards [(continuous_fst.tendsto (1 : T × S)).eventually t.pt_read,
      (continuous_snd.tendsto (1 : T × S)).eventually c.pt_read] with v hv hw
    exact Prod.ext hv hw

theorem productHolomorphic (t : IdentityChart T A) (c : IdentityChart S E)
    (ht : ∀ x y, t.pt (x+y) = t.pt x * t.pt y) (hc : c.Holomorphic) :
    (productChart t c).Holomorphic ∧
    ∀ x y, (productChart t c).bracket x y = (0,c.bracket x.2 y.2) := by
  let a := productChart t c
  let P := ContinuousLinearMap.fst ℂ A E
  let Q := ContinuousLinearMap.snd ℂ A E
  have hP : HasFDerivAt P P 0 := P.hasFDerivAt
  have hQ : HasFDerivAt Q Q 0 := Q.hasFDerivAt
  have tp : Tendsto P (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using P.continuous.tendsto 0
  have hconj (g : T × S) : a.conjugate g =ᶠ[𝓝 0]
      fun v => (v.1,c.conjugate g.2 v.2) := by
    filter_upwards [tp.eventually t.read_pt] with v hv
    change (t.read (g.1 * t.pt v.1 * g.1⁻¹),c.conjugate g.2 v.2) =
      (v.1,c.conjugate g.2 v.2)
    rw [mul_comm g.1,mul_assoc,mul_inv_cancel,mul_one]
    exact Prod.ext hv rfl
  have hm : ContDiffAt ℂ ∞ a.mulC 0 := by
    have hf : ContDiff ℂ ∞ (fun p : (A × E) × (A × E) => p.1) :=
      (ContinuousLinearMap.fst ℂ (A × E) (A × E)).contDiff
    have hs : ContDiff ℂ ∞ (fun p : (A × E) × (A × E) => p.2) :=
      (ContinuousLinearMap.snd ℂ (A × E) (A × E)).contDiff
    have h1 : ContDiff ℂ ∞ (fun p : (A × E) × (A × E) => p.1.1+p.2.1) :=
      (P.contDiff.comp hf).add (P.contDiff.comp hs)
    have h2 : ContDiff ℂ ∞ (fun p : (A × E) × (A × E) => (p.1.2,p.2.2)) :=
      (Q.contDiff.comp hf).prodMk (Q.contDiff.comp hs)
    have h3 : ContDiffAt ℂ ∞ (fun p : (A × E) × (A × E) => c.mulC (p.1.2,p.2.2)) 0 :=
      ContDiffAt.comp (g := c.mulC)
        (f := fun p : (A × E) × (A × E) => (p.1.2,p.2.2)) 0 hc.mul h2.contDiffAt
    have ts : Tendsto (fun p : (A × E) × (A × E) => p.1.1+p.2.1) (𝓝 0) (𝓝 0) := by
      have h := h1.continuous.tendsto 0
      change Tendsto _ _ (𝓝 ((0 : A)+0)) at h
      rwa [zero_add] at h
    apply (h1.contDiffAt.prodMk h3).congr_of_eventuallyEq
    filter_upwards [ts.eventually t.read_pt] with p hp
    change (t.read (t.pt p.1.1 * t.pt p.2.1),c.mulC (p.1.2,p.2.2)) =
      (p.1.1+p.2.1,c.mulC (p.1.2,p.2.2))
    rw [← ht]
    exact Prod.ext hp rfl
  have hi : ContDiffAt ℂ ∞ a.invC 0 := by
    have hn (v : A) : (t.pt v)⁻¹ = t.pt (-v) := by
      have he : t.pt v * (t.pt v)⁻¹ = t.pt v * t.pt (-v) := by
        rw [mul_inv_cancel,← ht,add_neg_cancel,t.pt_zero]
      exact mul_left_cancel he
    have tn : Tendsto (fun p : A × E => -p.1) (𝓝 0) (𝓝 0) := by
      have hh := tp.neg
      rw [neg_zero] at hh
      exact hh
    have h1 : ContDiffAt ℂ ∞ (fun p : A × E => -p.1) 0 := P.contDiff.neg.contDiffAt
    have h2 : ContDiffAt ℂ ∞ (fun p : A × E => c.invC p.2) 0 :=
      ContDiffAt.comp (g := c.invC) (f := ⇑Q) 0 hc.inv Q.contDiff.contDiffAt
    apply (h1.prodMk h2).congr_of_eventuallyEq
    filter_upwards [tn.eventually t.read_pt] with p hp
    change (t.read ((t.pt p.1)⁻¹),c.invC p.2) = (-p.1,c.invC p.2)
    rw [hn]
    exact Prod.ext hp rfl
  have ha : a.Holomorphic := by
    refine ⟨hm,hi,?_⟩
    intro g
    have h : ContDiffAt ℂ ∞ (fun v : A × E => c.conjugate g.2 v.2) 0 :=
      ContDiffAt.comp (g := c.conjugate g.2) (f := ⇑Q) 0 (hc.conj g.2) Q.contDiff.contDiffAt
    exact (P.contDiff.contDiffAt.prodMk h).congr_of_eventuallyEq (hconj g)
  have had (g : T × S) (v : A × E) : a.adjoint g v = (v.1,c.adjoint g.2 v.2) := by
    have h : HasFDerivAt (c.conjugate g.2) (c.adjoint g.2) (Q 0) := by
      rw [map_zero]
      exact ((hc.conj g.2).differentiableAt (by simp)).hasFDerivAt
    have hd := (hP.prodMk (h.comp 0 hQ)).congr_of_eventuallyEq (hconj g)
    exact congrArg (fun F : (A × E) →L[ℂ] (A × E) => F v) hd.fderiv
  refine ⟨ha,?_⟩
  intro x y
  have he : (fun v => a.adjoint (a.pt v) y) =
      (fun v : A × E => (y.1,c.adjoint (c.pt v.2) y.2)) :=
    funext fun v => had (a.pt v) y
  have hd := orbitDeriv ha y
  rw [he] at hd
  have hz : HasFDerivAt (fun _ : A × E => y.1) (0 : (A × E) →L[ℂ] A) 0 := by
    apply hasFDerivAt_const
  have hdy := orbitDeriv hc y.2
  have hdy' : HasFDerivAt (fun u => c.adjoint (c.pt u) y.2)
      ((ContinuousLinearMap.apply ℂ E y.2).comp c.infinitesimal) (Q 0) := by
    rw [map_zero]
    exact hdy
  have hd' := hz.prodMk (hdy'.comp 0 hQ)
  exact congrArg (fun F : (A × E) →L[ℂ] (A × E) => F x) (hd.unique hd')

/-- The projection of the finite kernel to the torus is finite. Hence
a point in the semisimple image has zero sufficiently small torus
coordinate. -/
theorem smallTorus [T2Space T] (t : IdentityChart T A)
    (q : T × S →* G) (hk : Finite q.ker) (D : Subgroup G)
    (hD : ∀ b ∈ D, ∃ s : S, q (1,s) = b) :
    ∀ᶠ x in 𝓝 (0 : A), ∀ s : S, q (t.pt x,s) ∈ D → x = 0 := by
  have hf : (q.ker : Set (T × S)).Finite := Set.finite_coe_iff.mp hk
  have hp := avoidFinite _ (hf.image Prod.fst)
  filter_upwards [t.read_pt,t.toOne.eventually hp] with x hx hx' s hs
  obtain ⟨v,hv⟩ := hD _ hs
  have hm : (t.pt x,s) * (1,v)⁻¹ ∈ q.ker := by
    change q ((t.pt x,s) * (1,v)⁻¹) = 1
    rw [map_mul,map_inv,hv,mul_inv_cancel]
  have he : t.pt x = 1 := by
    apply hx'
    refine ⟨(t.pt x,s) * (1,v)⁻¹,hm,?_⟩
    change t.pt x * (1 : T)⁻¹ = t.pt x
    rw [inv_one,mul_one]
  exact hx.symm.trans ((congrArg t.read he).trans t.read_one)

/-- Construct the subgroup chart by restricting the quotient chart.
The germ of the inclusion is the vertical linear map itself, so its
differential is computed directly on the subgroup inclusion. -/
theorem verticalChart (g : IdentityChart G (A × E)) (c : IdentityChart S E)
    (R : S →* G) (D : Subgroup G)
    (h0 : ∀ v, g.pt (0,v) = R (c.pt v))
    (hm : ∀ᶠ s in 𝓝 (1 : S), R s ∈ D)
    (hv : ∀ᶠ b : D in 𝓝 (1 : D), (g.read (b : G)).1 = 0) :
    ∃ d : IdentityChart D E, (∀ᶠ v in 𝓝 0, D.subtype (d.pt v) = R (c.pt v)) ∧
      (∀ᶠ v in 𝓝 (0 : E), g.read (D.subtype (d.pt v)) = (0,v)) ∧
      HasFDerivAt (fun v => g.read (D.subtype (d.pt v)))
        (ContinuousLinearMap.inr ℂ A E) 0 := by
  classical
  let f : E → D := fun v => if h : R (c.pt v) ∈ D then ⟨R (c.pt v),h⟩ else 1
  let p : D → E := fun b => (g.read (b : G)).2
  let j := ContinuousLinearMap.inr ℂ A E
  have hf : ∀ᶠ v in 𝓝 (0 : E), (f v : G) = R (c.pt v) := by
    filter_upwards [c.toOne.eventually hm] with v h
    simp only [f,dif_pos h]
  have tj : Tendsto j (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using j.continuous.tendsto 0
  have he : (fun v => g.read (f v : G)) =ᶠ[𝓝 0] j := by
    filter_upwards [hf,tj.eventually g.read_pt] with v h h'
    change g.read (f v : G) = (0,v)
    rw [h,← h0]
    exact h'
  have tf : Tendsto (fun v => (f v : G)) (𝓝 0) (𝓝 1) := by
    apply (g.toOne.comp tj).congr'
    exact hf.mono fun v h => (h0 v).trans h.symm
  have tf' : Tendsto f (𝓝 0) (𝓝 (1 : D)) := tendsto_subtype_rng.mpr tf
  have tv : Tendsto (fun b : D => (b : G)) (𝓝 1) (𝓝 1) :=
    continuous_subtype_val.tendsto _
  have tr : Tendsto p (𝓝 1) (𝓝 0) :=
    (continuous_snd.tendsto (0 : A × E)).comp (g.toZero.comp tv)
  have hf0 : f 0 = 1 := by
    apply Subtype.ext
    change (f 0 : G) = 1
    rw [hf.self_of_nhds,c.pt_zero,map_one]
  have hp1 : p 1 = 0 := by
    exact congrArg (fun v : A × E => v.2) g.read_one
  have hl : ∀ᶠ v in 𝓝 (0 : E), p (f v) = v :=
    he.mono fun _ h => congrArg Prod.snd h
  have hr : ∀ᶠ b in 𝓝 (1 : D), f (p b) = b := by
    filter_upwards [hv,tr.eventually hf,tv.eventually g.pt_read] with b h1 h2 h3
    have harg : (0,p b) = g.read (b : G) := Prod.ext h1.symm rfl
    apply Subtype.ext
    exact h2.trans ((h0 (p b)).symm.trans ((congrArg g.pt harg).trans h3))
  refine ⟨⟨p,f,hp1,hf0,tr,tf',hl,hr⟩,hf,?_,?_⟩
  · exact he
  · exact j.hasFDerivAt.congr_of_eventuallyEq he

end ComplexFiberBundle.Algebra.LieAlgebras.IdentityChart

end
