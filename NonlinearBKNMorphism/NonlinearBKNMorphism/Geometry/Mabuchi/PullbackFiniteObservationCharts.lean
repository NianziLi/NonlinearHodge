import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import NonlinearBKNMorphism.Geometry.Mabuchi.ProperKahlerPullback

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.Mabuchi.FiniteObservationCharts

/- Li–Sheng, arXiv 2602.13838v3, Lemma 5.26.
This is the finite-dimensional calculus step for the smooth orbit.
A separating family of scalar observations suffices. We successively
replace redundant parameters by observed coordinates, using the inverse
function theorem. At minimal redundancy the remaining fibers are constant.
The resulting inverse chart uses finitely many observations. -/

set_option maxHeartbeats 2700000

def UsesFinitelyMany {ι V : Type*} (q : (ι → ℝ) → V) : Prop :=
  ∃ J : Set ι, J.Finite ∧ ∀ u v : ι → ℝ, (∀ i ∈ J, u i = v i) → q u = q v

theorem smoothCoordinates {ι D V : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (q : (ι → ℝ) →L[ℝ] V) (hq : UsesFinitelyMany q)
    {f : D → ι → ℝ} {x : D}
    (hf : ∀ i, ContDiffAt ℝ ∞ (fun t => f t i) x) :
    ContDiffAt ℝ ∞ (fun t => q (f t)) x := by
  classical
  obtain ⟨J,hJ,he⟩ := hq
  let : Fintype ↥J := hJ.fintype
  let extend : (↥J → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun u i => if hi : i ∈ J then u ⟨i,hi⟩ else 0
      map_add' := by
        intro u v
        funext i
        by_cases hi : i ∈ J <;> simp [hi]
      map_smul' := by
        intro c u
        funext i
        by_cases hi : i ∈ J <;> simp [hi] }
  let C := LinearMap.toContinuousLinearMap (q.toLinearMap.comp extend)
  let g (t : D) (i : ↥J) := f t i.val
  have hg : ContDiffAt ℝ ∞ g x := contDiffAt_pi.mpr fun i => hf i.val
  have eq : (fun t => q (f t)) = C ∘ g := by
    funext t
    change q (f t) = q (extend (g t))
    apply he
    intro i hi
    change f t i = if h : i ∈ J then g t ⟨i,h⟩ else 0
    simp [hi,g]
  rw [eq]
  exact C.contDiff.contDiffAt.comp x hg

theorem openImage {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {U : Set X} (ho : IsOpen U)
    (hu : U ⊆ e.source) : IsOpen (e '' U) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  have h := e.map_source (hu hx)
  have hm : e.symm (e x) ∈ U := by
    rw [e.left_inv (hu hx)]
    exact hx
  filter_upwards [e.open_target.mem_nhds h,
    (e.symm.continuousAt h) (ho.mem_nhds hm)] with y hy hy'
  exact ⟨e.symm y,hy',e.right_inv hy⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/- The correction has derivative zero at a. Its inverse is smooth on
an open neighborhood, since the derivative in direction v stays nonzero. -/
private lemma changeOne {U : Set E} {f : E → ℝ} {a v : E}
    (ho : IsOpen U) (ha : a ∈ U)
    (hf : ∀ z ∈ U, ContDiffAt ℝ ∞ f z)
    (hv : fderiv ℝ f a v = 1) :
    ∃ (e : OpenPartialHomeomorph E E) (V : Set E),
      (∀ z, e z = z + (f z - fderiv ℝ f a z) • v) ∧
      IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ V ⊆ e.source ∧
      ∀ z ∈ V, ContDiffAt ℝ ∞ e.symm (e z) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let D := fderiv ℝ f a
  let F (z : E) := z + (f z - D z) • v
  let L (z : E) : E →L[ℝ] E :=
    ContinuousLinearMap.id ℝ E + (fderiv ℝ f z - D).smulRight v
  have hsm (z : E) (hz : z ∈ U) : ContDiffAt ℝ ∞ F z :=
    contDiffAt_id.add (((hf z hz).sub D.contDiff.contDiffAt).smul contDiffAt_const)
  have hF (z : E) (hz : z ∈ U) : HasFDerivAt F (L z) z :=
    (hasFDerivAt_id z).add
      ((((hf z hz).differentiableAt (by simp)).hasFDerivAt.sub D.hasFDerivAt).smul_const v)
  have hstrict : HasStrictFDerivAt F
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) a := by
    have h : L a = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := by
      apply ContinuousLinearMap.ext
      intro z
      change z + (D z - D z) • v = z
      rw [sub_self,zero_smul,add_zero]
    rw [← h,← (hF a ha).fderiv]
    have hC : ContDiffAt ℝ 1 F a := (hsm a ha).of_le (by simp)
    have hD := (hC.differentiableAt (by simp)).hasFDerivAt
    apply hC.hasStrictFDerivAt <;> first | exact hD | simp
  let e := hstrict.toOpenPartialHomeomorph F
  have ha' : a ∈ e.source := by
    exact hstrict.mem_toOpenPartialHomeomorph_source
  have hnon : {z | fderiv ℝ f z v ≠ 0} ∈ 𝓝 a := by
    have hc : ContinuousAt (fun z => fderiv ℝ f z v) a :=
      (show ContDiffAt ℝ ∞ (fderiv ℝ f) a from
        (hf a ha).fderiv_right (by simp)).continuousAt.clm_apply continuousAt_const
    have hm : fderiv ℝ f a v ∈ ({0} : Set ℝ)ᶜ := by
      change fderiv ℝ f a v ≠ 0
      rw [hv]
      exact one_ne_zero
    exact hc (isClosed_singleton.isOpen_compl.mem_nhds hm)
  obtain ⟨V,hV,hVo,hVa⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds ha) (inter_mem (e.open_source.mem_nhds ha') hnon))
  refine ⟨e,V,fun _ => rfl,hVo,⟨a,hVa⟩,fun _ h => (hV h).1,
    fun _ h => (hV h).2.1,?_⟩
  intro z hz
  have hzU := (hV hz).1
  have hzS := (hV hz).2.1
  have hn : fderiv ℝ f z v ≠ 0 := (hV hz).2.2
  let B := fderiv ℝ f z - D
  have hu : (1 : ℝ) + B v ≠ 0 := by
    change 1 + (fderiv ℝ f z v - fderiv ℝ f a v) ≠ 0
    rw [hv,add_comm,sub_add_cancel]
    exact hn
  have hb : Function.Bijective (L z).toLinearMap := by
    constructor
    · intro x y he
      change x + B x • v = y + B y • v at he
      have hh := congrArg B he
      simp only [map_add,map_smul,smul_eq_mul] at hh
      have hxy : B x = B y := by
        apply mul_right_cancel₀ hu
        simpa only [mul_add,mul_one] using hh
      rw [hxy] at he
      exact add_right_cancel he
    · intro y
      let c := B y / (1 + B v)
      refine ⟨y - c • v,?_⟩
      change y - c • v + B (y - c • v) • v = y
      have hc : B (y - c • v) = c := by
        rw [map_sub,map_smul,smul_eq_mul,sub_eq_iff_eq_add]
        calc
          B y = c * (1 + B v) := (div_mul_cancel₀ (B y) hu).symm
          _ = c + c * B v := by rw [mul_add,mul_one]
      rw [hc,sub_add_cancel]
  let A : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (L z).toLinearMap hb).toContinuousLinearEquiv
  have hd : HasFDerivAt e (A : E →L[ℝ] E) z := hF z hzU
  have hc : ContDiffAt ℝ ∞ e z := hsm z hzU
  have hd' : HasFDerivAt e (A : E →L[ℝ] E) (e.symm (e z)) := by
    rw [e.left_inv hzS]
    exact hd
  have hc' : ContDiffAt ℝ ∞ e (e.symm (e z)) := by
    rw [e.left_inv hzS]
    exact hc
  have ht := e.map_source hzS
  apply e.contDiffAt_symm <;> assumption

variable {X ι : Type*} [TopologicalSpace X]

private structure Sheet (ev : X → ι → ℝ) (reg : (E → X) → E → Prop) where
  p : E →L[ℝ] E
  q : (ι → ℝ) →L[ℝ] E
  support : UsesFinitelyMany q
  pp : ∀ x, p (p x) = p x
  pq : ∀ y, p (q y) = 0
  U : Set E
  ho : IsOpen U
  hn : U.Nonempty
  F : E → X
  hr : ∀ x ∈ U, reg F x
  op : ∀ V : Set E, V ⊆ U → IsOpen V → IsOpen (F '' V)
  eqn : ∀ x ∈ U, q (ev (F x)) = x - p x

variable {ev : X → ι → ℝ} {reg : (E → X) → E → Prop}

private lemma improve
    (pre : ∀ (F : E → X) (l : E → E) (x : E),
      reg F (l x) → ContDiffAt ℝ ∞ l x → reg (F ∘ l) x)
    (A : Sheet ev reg) (i : ι) (a v : E) (ha : a ∈ A.U) (hv : A.p v = v)
    (hf : ∀ x ∈ A.U, ContDiffAt ℝ ∞ (fun y => ev (A.F y) i) x)
    (h1 : fderiv ℝ (fun y => ev (A.F y) i) a v = 1) :
    ∃ B : Sheet ev reg,
      LinearMap.range B.p.toLinearMap < LinearMap.range A.p.toLinearMap := by
  let f (z : E) := ev (A.F z) i
  let D := fderiv ℝ f a
  have hd : D v = 1 := h1
  obtain ⟨e,V,he,hVo,hVn,hVU,hVe,hi⟩ :=
    changeOne (f := f) (v := v) A.ho ha hf h1
  let p := A.p - (D.comp A.p).smulRight v
  let C := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let q : (ι → ℝ) →L[ℝ] E := A.q + C.comp
    ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) - D.comp A.q)
  have hp (z : E) : p z = A.p z - D (A.p z) • v := rfl
  have hq (u : ι → ℝ) : q u = A.q u + (u i - D (A.q u)) • v := rfl
  have hs : UsesFinitelyMany q := by
    obtain ⟨J,hJ,hJ'⟩ := A.support
    refine ⟨insert i J,hJ.insert i,?_⟩
    intro u t h
    have hqt := hJ' u t (fun j hj => h j (Or.inr hj))
    rw [hq u,hq t,hqt,h i (Or.inl rfl)]
  have hfix (z : E) : A.p (p z) = p z := by
    rw [hp z,map_sub,A.pp,map_smul,hv]
  have hzero (z : E) : D (p z) = 0 := by
    rw [hp z,map_sub,map_smul,hd,smul_eq_mul,mul_one,sub_self]
  have hpp (z : E) : p (p z) = p z := by
    rw [hp (p z),hfix,hzero,zero_smul,sub_zero]
  have hpv : p v = 0 := by
    rw [hp,hv,hd,one_smul,sub_self]
  have hpq (u : ι → ℝ) : p (q u) = 0 := by
    rw [hq,map_add,map_smul,hpv,smul_zero,add_zero,hp,A.pq,map_zero,zero_smul,sub_zero]
  have hlt : LinearMap.range p.toLinearMap < LinearMap.range A.p.toLinearMap := by
    refine lt_of_le_not_ge ?_ ?_
    · rintro _ ⟨z,rfl⟩
      exact ⟨p z,hfix z⟩
    · intro h
      obtain ⟨z,hz⟩ := h (show v ∈ LinearMap.range A.p.toLinearMap from ⟨v,hv⟩)
      change p z = v at hz
      have h' := hzero z
      rw [hz,hd] at h'
      exact one_ne_zero h'
  refine ⟨⟨p,q,hs,hpp,hpq,e '' V,openImage e hVo hVe,hVn.image e,
    A.F ∘ e.symm,?_,?_,?_⟩,hlt⟩
  · rintro _ ⟨z,hz,rfl⟩
    refine pre A.F e.symm (e z) ?_ (hi z hz)
    rw [e.left_inv (hVe hz)]
    exact A.hr _ (hVU hz)
  · intro T hT ho
    have ht : T ⊆ e.target := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := hT hy
      exact e.map_source (hVe hz)
    rw [Set.image_comp]
    refine A.op _ ?_ (openImage e.symm ho ht)
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := hT hy
    rw [e.left_inv (hVe hz)]
    exact hVU hz
  · rintro _ ⟨z,hz,rfl⟩
    change q (ev (A.F (e.symm (e z)))) = e z - p (e z)
    rw [e.left_inv (hVe hz),hq,A.eqn z (hVU hz)]
    change (z - A.p z) + (f z - D (z - A.p z)) • v = e z - p (e z)
    rw [he z,map_add p,map_smul p,hpv,smul_zero,add_zero,hp z,map_sub D]
    change (z - A.p z) + (f z - (D z - D (A.p z))) • v =
      z + (f z - D z) • v - (A.p z - D (A.p z) • v)
    rw [show f z - (D z - D (A.p z)) = f z - D z + D (A.p z) by ring,add_smul]
    abel

private lemma stationary (A₀ : Sheet ev reg)
    (scalar : ∀ (F : E → X) (x : E), reg F x → ∀ i,
      ContDiffAt ℝ ∞ (fun y => ev (F y) i) x)
    (pre : ∀ (F : E → X) (l : E → E) (x : E),
      reg F (l x) → ContDiffAt ℝ ∞ l x → reg (F ∘ l) x) :
    ∃ A : Sheet ev reg, ∀ z ∈ A.U, ∀ i v, A.p v = v →
      fderiv ℝ (fun y => ev (A.F y) i) z v = 0 := by
  classical
  let P (d : ℕ) := ∃ A : Sheet ev reg,
    Module.finrank ℝ (LinearMap.range A.p.toLinearMap) = d
  have hex : ∃ d, P d := ⟨_,A₀,rfl⟩
  obtain ⟨A,hA⟩ := Nat.find_spec hex
  refine ⟨A,?_⟩
  intro z hz i v hv
  let f (y : E) := ev (A.F y) i
  let D := fderiv ℝ f z
  change D v = 0
  by_contra hn
  let w := (D v)⁻¹ • v
  have hw : A.p w = w := by
    dsimp only [w]
    rw [map_smul,hv]
  have h1 : D w = 1 := by
    dsimp only [w]
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hn]
  obtain ⟨B,hlt⟩ := improve pre A i z w hz hw
    (fun t ht => scalar A.F t (A.hr t ht) i) h1
  have hle : Nat.find hex ≤ Module.finrank ℝ (LinearMap.range B.p.toLinearMap) :=
    Nat.find_min' hex ⟨B,rfl⟩
  rw [← hA] at hle
  exact hlt.ne (Submodule.eq_of_le_of_finrank_le hlt.le hle)

omit [FiniteDimensional ℝ E] in
private lemma equalOnLine {a x y : E} {r : ℝ} {f : E → ℝ}
    (hx : x ∈ ball a r) (hy : y ∈ ball a r)
    (hf : ∀ z ∈ ball a r, DifferentiableAt ℝ f z)
    (h0 : ∀ z ∈ ball a r, fderiv ℝ f z (y-x) = 0) : f x = f y := by
  let l (t : ℝ) := x + t • (y-x)
  have hl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : l t ∈ ball a r := by
    have he : l t = (1-t) • x + t • y := by
      dsimp only [l]
      rw [smul_sub,sub_smul,one_smul]
      abel
    rw [he]
    exact (convex_ball a r) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hd (t : ℝ) : HasDerivAt l (y-x) t := by
    simpa only [l,one_smul] using
      (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
  have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => f (l s)) 0 t := by
    have hh := (hf _ (hl t ht)).hasFDerivAt.comp_hasDerivAt t (hd t)
    rw [h0 _ (hl t ht)] at hh
    exact hh
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope (fun t => f (l t)) (fun _ => 0)
    (show (0 : ℝ) < 1 from zero_lt_one)
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => h t ⟨ht.1.le,ht.2.le⟩)
  have hle0 : l 0 = x := by simp only [l,zero_smul,add_zero]
  have hle1 : l 1 = y := by
    dsimp only [l]
    rw [one_smul,add_comm,sub_add_cancel]
  have heq : (0 : ℝ) = f y - f x := by
    simpa only [hle0,hle1,sub_zero,div_one] using he
  exact (sub_eq_zero.mp heq.symm).symm

/-- An open smooth parametrization has a nonempty open piece which is a
smooth graph over finitely many linear combinations of observations.
The regularity predicate is retained for the entire family, allowing
joint smoothness in additional spatial variables. -/
theorem localGraph (obs : X → ι → ℝ) (sep : Function.Injective obs)
    (regular : (E → X) → E → Prop)
    (scalar : ∀ (F : E → X) (x : E), regular F x → ∀ i,
      ContDiffAt ℝ ∞ (fun y => obs (F y) i) x)
    (pre : ∀ (F : E → X) (l : E → E) (x : E),
      regular F (l x) → ContDiffAt ℝ ∞ l x → regular (F ∘ l) x)
    {Ω : Set E} (ho : IsOpen Ω) (hn : Ω.Nonempty) (F : E → X)
    (hr : ∀ x ∈ Ω, regular F x)
    (hop : ∀ U : Set E, U ⊆ Ω → IsOpen U → IsOpen (F '' U)) :
    ∃ (M : Submodule ℝ E) (V : Set M) (σ : M → E) (H : E → X)
      (q : (ι → ℝ) →L[ℝ] M),
      IsOpen V ∧ V.Nonempty ∧ IsOpen ((H ∘ σ) '' V) ∧
      ContDiff ℝ ∞ σ ∧ (∀ t ∈ V, regular H (σ t)) ∧
      UsesFinitelyMany q ∧ ∀ t ∈ V, q (obs (H (σ t))) = t := by
  let A₀ : Sheet obs regular :=
    { p := ContinuousLinearMap.id ℝ E
      q := 0
      support := ⟨∅,Set.finite_empty,fun _ _ _ => rfl⟩
      pp := fun _ => rfl
      pq := fun _ => rfl
      U := Ω
      ho := ho
      hn := hn
      F := F
      hr := hr
      op := hop
      eqn := fun x _ => (sub_self x).symm }
  obtain ⟨A,hzero⟩ := stationary A₀ scalar pre
  obtain ⟨x,hx⟩ := A.hn
  obtain ⟨r,hr',hsub⟩ := Metric.mem_nhds_iff.mp (A.ho.mem_nhds hx)
  let M := LinearMap.ker A.p.toLinearMap
  let pr (z : E) : M := ⟨z - A.p z,by
    change A.p (z - A.p z) = 0
    rw [map_sub,A.pp,sub_self]⟩
  let σ (u : M) : E := (u : E) + A.p x
  have hs : ContDiff ℝ ∞ σ := M.subtypeL.contDiff.add contDiff_const
  let V := σ ⁻¹' ball x r
  have hv : IsOpen V := isOpen_ball.preimage hs.continuous
  have hvn : V.Nonempty := by
    refine ⟨pr x,?_⟩
    change σ (pr x) ∈ ball x r
    rw [show σ (pr x) = x from sub_add_cancel x (A.p x)]
    exact Metric.mem_ball_self hr'
  have hpr (u : M) : σ u - A.p (σ u) = (u : E) := by
    have hu : A.p (u : E) = 0 := u.property
    change (u : E) + A.p x - A.p ((u : E) + A.p x) = (u : E)
    rw [map_add,hu,A.pp,zero_add]
    abel
  let q : (ι → ℝ) →L[ℝ] M := A.q.codRestrict M (fun t => A.pq t)
  refine ⟨M,V,σ,A.F,q,hv,hvn,?_,hs,fun t ht => A.hr _ (hsub ht),?_,?_⟩
  · let k (z : E) := z - A.p z + A.p x
    have hk : Continuous k := (continuous_id.sub A.p.continuous).add continuous_const
    let W := ball x r ∩ k ⁻¹' ball x r
    have he : (A.F ∘ σ) '' V = A.F '' W := by
      ext y
      constructor
      · rintro ⟨u,hu,rfl⟩
        refine ⟨σ u,⟨hu,?_⟩,rfl⟩
        change σ u - A.p (σ u) + A.p x ∈ ball x r
        rw [hpr]
        exact hu
      · rintro ⟨z,⟨hz,ht⟩,rfl⟩
        refine ⟨pr z,ht,?_⟩
        apply sep
        funext i
        change obs (A.F (k z)) i = obs (A.F z) i
        have hdir : A.p (z - k z) = z - k z := by
          simp only [k,map_sub,map_add,A.pp]
          abel
        exact equalOnLine (a := x) (r := r) (x := k z) (y := z)
          (f := fun t => obs (A.F t) i) ht hz
          (fun t ht' => (scalar A.F t (A.hr t (hsub ht')) i).differentiableAt (by simp))
          (fun t ht' => hzero t (hsub ht') i _ hdir)
    rw [he]
    exact A.op W (fun _ h => hsub h.1) (isOpen_ball.inter (isOpen_ball.preimage hk))
  · obtain ⟨J,hJ,h⟩ := A.support
    exact ⟨J,hJ,fun u v he => Subtype.ext (h u v he)⟩
  · intro t ht
    apply Subtype.ext
    change A.q (obs (A.F (σ t))) = (t : E)
    exact (A.eqn _ (hsub ht)).trans (hpr t)

end ComplexFiberBundle.Geometry.Mabuchi.FiniteObservationCharts

end

/-! Li–Sheng, Lemma 5.26. The embedded charts are built on the actual
de Rham class. All tensor coordinates are evaluated in the preferred
local charts of the manifold, with joint regularity in its variables
and the real chart parameters. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
namespace ComplexFiberBundle.Geometry.Mabuchi
open FiniteObservationCharts

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

namespace TensorSamples
section Real
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y]


private lemma centerChartD (a : Y) :
    NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive.chartD a (chartAt E a a) = ContinuousLinearMap.id ℝ E := by
  have hm := (chartAt E a).map_source (mem_chart_source E a)
  have he : transition a a =ᶠ[𝓝 (chartAt E a a)] (id : E → E) := by
    filter_upwards [(chartAt E a).open_target.mem_nhds hm] with z hz
    exact (chartAt E a).right_inv hz
  unfold NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive.chartD
  rw [(chartAt E a).left_inv (mem_chart_source E a)]
  have hd : fderiv ℝ (transition a a) (chartAt E a a) =
      fderiv ℝ id (chartAt E a a) := he.fderiv_eq
  exact hd.trans (hasFDerivAt_id _).fderiv


private lemma center (w : Y → Bil E) (a : Y) :
    twoChart w a (chartAt E a a) = w a := by
  rw [twoChart,centerChartD,(chartAt E a).left_inv (mem_chart_source E a)]
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rfl

private def ChartSmooth (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] (f : Y → Y) : Prop :=
  Continuous f ∧ ∀ (a b : Y) (x : E),
    x ∈ (chartAt E a).target →
    f ((chartAt E a).symm x) ∈ (chartAt E b).source →
    ContDiffAt ℝ ∞ (coordinates E f a b) x

private lemma nearTarget {f : Y → Y} (hf : ChartSmooth E f)
    (a b : Y) (x : E) (hx : x ∈ (chartAt E a).target)
    (hb : f ((chartAt E a).symm x) ∈ (chartAt E b).source) :
    ∀ᶠ z in 𝓝 x, f ((chartAt E a).symm z) ∈ (chartAt E b).source := by
  have h : ContinuousAt (fun z => f ((chartAt E a).symm z)) x :=
    hf.1.continuousAt.comp ((chartAt E a).symm.continuousAt hx)
  exact h ((chartAt E b).open_source.mem_nhds hb)

private lemma centerSmooth {f : Y → Y} (hf : ChartSmooth E f) (y : Y) :
    ContDiffAt ℝ ∞ (coordinates E f y (f y)) (chartAt E y y) := by
  apply hf.2 y (f y) _ ((chartAt E y).map_source (mem_chart_source E y))
  rw [(chartAt E y).left_inv (mem_chart_source E y)]
  exact mem_chart_source E _

/-- The chain rule square for passage from fixed charts to the preferred
charts at the point and its image. -/
private lemma frameSquare {f : Y → Y}
    (hi : ChartSmooth E (id : Y → Y)) (hf : ChartSmooth E f)
    (a b : Y) (x : E) (hx : x ∈ (chartAt E a).target)
    (hb : f ((chartAt E a).symm x) ∈ (chartAt E b).source) (v : E) :
    tangentLinear E f ((chartAt E a).symm x)
      (fderiv ℝ (coordinates E (id : Y → Y) a ((chartAt E a).symm x)) x v) =
    fderiv ℝ (coordinates E (id : Y → Y) b
      ((chartAt E b).symm (coordinates E f a b x)))
      (coordinates E f a b x) (fderiv ℝ (coordinates E f a b) x v) := by
  let y := (chartAt E a).symm x
  let r := coordinates E (id : Y → Y) a y
  let s := coordinates E (id : Y → Y) b (f y)
  let g := coordinates E f a b
  let k := coordinates E f y (f y)
  have hr : DifferentiableAt ℝ r x :=
    (hi.2 a y x hx (mem_chart_source E y)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ g x :=
    (hf.2 a b x hx hb).differentiableAt (by simp)
  have hk : DifferentiableAt ℝ k (r x) :=
    (centerSmooth hf y).differentiableAt (by simp)
  have hy : (chartAt E b).symm (g x) = f y := (chartAt E b).left_inv hb
  have hsrc : (chartAt E b).symm (g x) ∈ (chartAt E (f y)).source := by
    rw [hy]
    exact mem_chart_source E _
  have hs : DifferentiableAt ℝ s (g x) :=
    (hi.2 b (f y) (g x) ((chartAt E b).map_source hb) hsrc).differentiableAt
      (by simp)
  have he : k ∘ r =ᶠ[𝓝 x] s ∘ g := by
    filter_upwards [nearTarget hi a y x hx (mem_chart_source E y),
      nearTarget hf a b x hx hb] with z hz hz'
    change (chartAt E a).symm z ∈ (chartAt E y).source at hz
    change chartAt E (f y)
        (f ((chartAt E y).symm (chartAt E y ((chartAt E a).symm z)))) =
      chartAt E (f y)
        ((chartAt E b).symm (chartAt E b (f ((chartAt E a).symm z))))
    rw [(chartAt E y).left_inv hz, (chartAt E b).left_inv hz']
  have hd := (hk.hasFDerivAt.comp x hr.hasFDerivAt).fderiv.symm.trans
    (he.fderiv_eq.trans (hs.hasFDerivAt.comp x hg.hasFDerivAt).fderiv)
  change fderiv ℝ k (r x) (fderiv ℝ r x v) =
    fderiv ℝ (coordinates E (id : Y → Y) b ((chartAt E b).symm (g x)))
      (g x) (fderiv ℝ g x v)
  rw [hy]
  exact DFunLike.congr_fun hd v

private lemma twoInCharts {f : Y → Y}
    (hi : ChartSmooth E (id : Y → Y)) (hf : ChartSmooth E f)
    (θ : Y → Bil E) (a b : Y) (x : E)
    (hx : x ∈ (chartAt E a).target)
    (hb : f ((chartAt E a).symm x) ∈ (chartAt E b).source) :
    twoChart (pullTwo θ f) a =ᶠ[𝓝 x]
      pullTwo (twoChart θ b) (coordinates E f a b) := by
  filter_upwards [(chartAt E a).open_target.mem_nhds hx,
    nearTarget hf a b x hx hb] with z hz hy
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hpoint : f ((chartAt E a).symm z) =
      (chartAt E b).symm (coordinates E f a b z) :=
    ((chartAt E b).left_inv hy).symm
  have hu := congrArg₂ (fun (p : Y) (w : E) => θ p w) hpoint
    (frameSquare hi hf a b z hz hy u)
  have hv := frameSquare hi hf a b z hz hy v
  have hval := congrArg₂ (fun (l : E →L[ℝ] ℝ) (w : E) => l w) hu hv
  exact hval


open IsManifold

variable [IsManifold 𝓘(ℝ,E) ∞ Y]



private lemma forwardChart {a y : Y} (h : y ∈ (chartAt E a).source) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E a) y := by
  have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E a) (chartAt E a).source := by
    apply contMDiffOn_chart
  exact hc.contMDiffAt ((chartAt E a).open_source.mem_nhds h)

private lemma inverseChart {a : Y} {z : E} (h : z ∈ (chartAt E a).target) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E a).symm z := by
  have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E a).symm (chartAt E a).target := by
    apply contMDiffOn_chart_symm
  exact hc.contMDiffAt ((chartAt E a).open_target.mem_nhds h)


private lemma chartSmooth {g : Y → Y} (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ g) :
    ChartSmooth E g := by
  refine ⟨h.continuous,?_⟩
  intro a b z hz hb
  exact contMDiffAt_iff_contDiffAt.mp
    ((forwardChart hb).comp z ((h _).comp z (inverseChart hz)))

lemma pull_comp (w : Y → Bil E) {f g : Y → Y}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ g) :
    pullTwo w (g ∘ f) = pullTwo (pullTwo w g) f := by
  funext x
  have hxy := mem_chart_source E x
  have hb : f ((chartAt E x).symm (chartAt E x x)) ∈ (chartAt E (f x)).source := by
    rw [(chartAt E x).left_inv hxy]
    exact mem_chart_source E _
  have ht := (twoInCharts (chartSmooth contMDiff_id) (chartSmooth hf) (pullTwo w g)
    x (f x) _ ((chartAt E x).map_source hxy) hb).eq_of_nhds
  rw [center] at ht
  have h0 : coordinates E f x (f x) (chartAt E x x) = chartAt E (f x) (f x) := by
    rw [coordinates,(chartAt E x).left_inv hxy]
  let F := coordinates E f x (f x)
  let G := coordinates E g (f x) (g (f x))
  have he : coordinates E (g ∘ f) x (g (f x)) =ᶠ[𝓝 (chartAt E x x)] G ∘ F := by
    filter_upwards [nearTarget (chartSmooth hf) x (f x) _ ((chartAt E x).map_source hxy) hb]
      with z hz
    simp only [G,F,coordinates,Function.comp_apply,(chartAt E (f x)).left_inv hz]
  have hF := ((centerSmooth (chartSmooth hf) x).differentiableAt (by simp)).hasFDerivAt
  have hG : HasFDerivAt G (fderiv ℝ G (chartAt E (f x) (f x))) (F (chartAt E x x)) := by
    rw [show F _ = _ from h0]
    exact ((centerSmooth (chartSmooth hg) (f x)).differentiableAt (by simp)).hasFDerivAt
  have hd := ((hG.comp _ hF).congr_of_eventuallyEq he).fderiv
  rw [ht]
  change reparam (w (g (f x))) (fderiv ℝ (coordinates E (g ∘ f) x (g (f x))) _) =
    reparam (twoChart (pullTwo w g) (f x) (F (chartAt E x x))) (fderiv ℝ F _)
  rw [hd,show F _ = _ from h0,center]
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rfl


variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Tensor coefficients vary smoothly in a parameter and the point
of the manifold. -/
def JointSmooth (w : D → Y → Bil E) (x : D) : Prop :=
  ∀ a z, z ∈ (chartAt E a).target →
    ContDiffAt ℝ ∞ (fun t : D × E => twoChart (w t.1) a t.2) (x,z)

lemma joint_pull {f : D → Y → Y} {w : D → Y → Bil E} {x : D}
    (hw : JointSmooth w x)
    (hs : ∀ t, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (f t))
    (hf : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun p : D × Y => f p.1 p.2)) :
    JointSmooth (fun t => pullTwo (w t) (f t)) x := by
  intro a z hz
  let b := f x ((chartAt E a).symm z)
  let Φ (p : D × E) := coordinates E (f p.1) a b p.2
  let r (p : D × E) := f p.1 ((chartAt E a).symm p.2)
  have hb : r (x,z) ∈ (chartAt E b).source := mem_chart_source E b
  have h1 : ContDiffAt ℝ ∞ (fun p : D × E => p.1) (x,z) := contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun p : D × E => p.2) (x,z) := contDiffAt_snd
  have hc := (inverseChart hz).comp (x,z) (contMDiffAt_iff_contDiffAt.mpr h2)
  have hm : ContMDiffAt 𝓘(ℝ,D × E) 𝓘(ℝ,E) ∞ r (x,z) :=
    (hf _).comp (x,z) ((contMDiffAt_iff_contDiffAt.mpr h1).prodMk hc)
  have hΦ : ContDiffAt ℝ ∞ Φ (x,z) :=
    contMDiffAt_iff_contDiffAt.mp ((forwardChart hb).comp (x,z) hm)
  let L (p : D × E) := (fderiv ℝ Φ p).comp (ContinuousLinearMap.inr ℝ D E)
  have hL : ContDiffAt ℝ ∞ L (x,z) :=
    (hΦ.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
  have hA0 := hw b (Φ (x,z)) ((chartAt E b).map_source hb)
  have hA : ContDiffAt ℝ ∞
      (fun p : D × E => twoChart (w p.1) b (Φ p)) (x,z) :=
    hA0.comp (f := fun p : D × E => (p.1, Φ p)) (x,z) (h1.prodMk hΦ)
  have hC : ContDiffAt ℝ ∞
      (fun p => (ContinuousLinearMap.compL ℝ E E ℝ).flip (L p)) (x,z) :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip.contDiff.contDiffAt.comp (x,z) hL
  have hT : ContDiffAt ℝ ∞
      (fun p : D × E => reparam (twoChart (w p.1) b (Φ p)) (L p)) (x,z) :=
    hC.clm_comp (hA.clm_comp hL)
  have h1' : ContDiffAt ℝ 1 Φ (x,z) := hΦ.of_le (by simp)
  have hd : ∀ᶠ p in 𝓝 (x,z), DifferentiableAt ℝ Φ p :=
    (h1'.eventually (by simp)).mono
      (fun _ h => h.differentiableAt_one)
  have hz' : ∀ᶠ p : D × E in 𝓝 (x,z), p.2 ∈ (chartAt E a).target :=
    h2.continuousAt ((chartAt E a).open_target.mem_nhds hz)
  have hb' : ∀ᶠ p : D × E in 𝓝 (x,z), r p ∈ (chartAt E b).source :=
    hm.continuousAt ((chartAt E b).open_source.mem_nhds hb)
  apply hT.congr_of_eventuallyEq
  filter_upwards [hd,hz',hb'] with p hp hzp hbp
  have he := (twoInCharts (chartSmooth contMDiff_id) (chartSmooth (hs p.1))
    (w p.1) a b _ hzp hbp).eq_of_nhds
  have hh : HasFDerivAt (fun y : E => (p.1,y)) (ContinuousLinearMap.inr ℝ D E) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have he' : fderiv ℝ (coordinates E (f p.1) a b) p.2 = L p :=
    (hp.hasFDerivAt.comp (f := fun y : E => (p.1,y)) p.2 hh).fderiv
  change twoChart (pullTwo (w p.1) (f p.1)) a p.2 = _
  rw [he]
  change reparam _ (fderiv ℝ (coordinates E (f p.1) a b) p.2) = _
  rw [he']

end Real


variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] {w0 : Y → Bil E}

/-- A scalar tensor measurement in the preferred frame. -/
def readForm (w : ↥(H0 w0)) (p : Y × E × E) : ℝ := w.val p.1 p.2.1 p.2.2

private lemma readForm_injective : Function.Injective (readForm (w0 := w0)) := by
  intro a b he
  apply Subtype.ext
  funext y
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  exact congrFun he (y,u,v)

private lemma continuousRead [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] (w0 : Y → Bil E) :
    let : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
    Continuous (readForm (w0 := w0)) := by
  let : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
  apply continuous_pi
  rintro ⟨y,u,v⟩
  apply continuous_iff_continuousAt.mpr
  intro w
  let e (q : ↥(H0 w0)) (t : E × E × E) :=
    twoChart q.val y t.1 t.2.1 (Complex.I • t.2.2)
  let t := (chartAt E y y,u, -(Complex.I • v))
  have hc := (SmoothJetFamilies.joint_chart_evaluation w0 y e (fun _ _ _ => rfl)
    w t ((chartAt E y).map_source (mem_chart_source E y))).1
  have hcomp : ContinuousAt (fun q => e q t) w :=
    hc.comp (f := fun q : ↥(H0 w0) => (q,t)) (continuousAt_id.prodMk continuousAt_const)
  have he : (fun q => e q t) = (fun q : ↥(H0 w0) => readForm q (y,u,v)) := by
    funext q
    simp only [e,t,center,smul_neg,smul_smul,Complex.I_mul_I,neg_smul,one_smul,neg_neg]
    rfl
  rwa [he] at hcomp

variable {D D' : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup D'] [NormedSpace ℝ D']

private lemma sample {f : D → ↥(H0 w0)} {x : D}
    (hf : JointSmooth (fun t => (f t).val) x) (i : Y × E × E) :
    ContDiffAt ℝ ∞ (fun t => readForm (f t) i) x := by
  rcases i with ⟨y,u,v⟩
  have ht : ContDiffAt ℝ ∞ (fun t : D => (t,chartAt E y y)) x :=
    contDiffAt_id.prodMk contDiffAt_const
  have he : (fun t => (f t).val y) =
      (fun p : D × E => twoChart (f p.1).val y p.2) ∘ (fun t => (t,chartAt E y y)) := by
    funext t
    rw [Function.comp_apply,center]
  have hs : ContDiffAt ℝ ∞ (fun t => (f t).val y) x := by
    rw [he]
    exact (hf y _ ((chartAt E y).map_source (mem_chart_source E y))).comp x ht
  exact (hs.clm_apply contDiffAt_const).clm_apply contDiffAt_const

omit [NormedSpace ℂ E] in
private lemma precomp {f : D → Y → Bil E} {g : D' → D} {x : D'}
    (hf : JointSmooth f (g x)) (hg : ContDiffAt ℝ ∞ g x) :
    JointSmooth (f ∘ g) x := by
  intro a z hz
  exact (hf a z hz).comp (x,z) ((hg.comp (x,z) contDiffAt_fst).prodMk contDiffAt_snd)

end TensorSamples
open TensorSamples

/-- Finite-dimensional open charts inside the de Rham Kähler class.
The inverse coordinates are continuous linear functions of finitely many
ambient tensor evaluations. The model is the same at every orbit point. -/
def HasEmbeddedCharts {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]
    {w0 : Y → Bil E} (S : Set ↥(H0 w0)) : Prop :=
  let : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
  ∃ (d : ℕ) (M : Submodule ℝ (Fin d → ℝ)), ∀ a : ↥S,
    ∃ (U : Set M) (F : M → ↥S) (q : (Y × E × E → ℝ) →L[ℝ] M),
      IsOpen U ∧ IsOpen (F '' U) ∧ a ∈ F '' U ∧ ContinuousOn F U ∧
      (∀ x ∈ U, JointSmooth (fun t => (F t).val.val) x) ∧
      UsesFinitelyMany q ∧ Continuous (fun w : ↥(H0 w0) => q (readForm w)) ∧
      (∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
        (p : B → ↥(H0 w0)) (x : B), JointSmooth (fun y => (p y).val) x →
          ContDiffAt ℝ ∞ (fun y => q (readForm (p y))) x) ∧
      ∀ x ∈ U, q (readForm (F x).val) = x

namespace TensorSamples


variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] {w0 : Y → Bil E}
    {S : Set ↥(H0 w0)}

private def Relabel (T : ↥S → ↥S) : Prop :=
  ∃ g : Y → Y, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ g ∧
    ∀ a : ↥S, (T a).val.val = pullTwo a.val.val g

private lemma translatedSmooth [IsManifold 𝓘(ℝ,E) ∞ Y] {T : ↥S → ↥S} (hT : Relabel T)
    {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {F : D → ↥S} {x : D} (hf : JointSmooth (fun t => (F t).val.val) x) :
    JointSmooth (fun t => (T (F t)).val.val) x := by
  obtain ⟨g,hg,he⟩ := hT
  simp only [he]
  exact joint_pull (f := fun _ => g) hf (fun _ => hg) (hg.comp contMDiff_snd)

private lemma translatedCoordinates {T : ↥S → ↥S} (hT : Relabel T)
    {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (q : (Y × E × E → ℝ) →L[ℝ] D) (hq : UsesFinitelyMany q) :
    ∃ q' : (Y × E × E → ℝ) →L[ℝ] D, UsesFinitelyMany q' ∧
      ∀ a : ↥S, q' (readForm a.val) = q (readForm (T a).val) := by
  obtain ⟨g,_,he⟩ := hT
  let τ (i : Y × E × E) :=
    (g i.1,tangentLinear E g i.1 i.2.1,tangentLinear E g i.1 i.2.2)
  let R : (Y × E × E → ℝ) →L[ℝ] (Y × E × E → ℝ) :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (τ i))
  have hr (a : ↥S) : R (readForm a.val) = readForm (T a).val := by
    funext i
    change readForm a.val (τ i) = (T a).val.val i.1 i.2.1 i.2.2
    rw [he]
    rfl
  refine ⟨q.comp R,?_,fun a => congrArg q (hr a)⟩
  obtain ⟨J,hJ,h⟩ := hq
  refine ⟨τ '' J,hJ.image τ,?_⟩
  intro u v h'
  exact h (R u) (R v) (fun i hi => h' _ ⟨i,hi,rfl⟩)

private theorem assemble [IsManifold 𝓘(ℝ,E) ∞ Y]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] {d : ℕ} {U : Set (Fin d → ℝ)}
    (ho : IsOpen U) (hn : U.Nonempty) (F : (Fin d → ℝ) → ↥S) :
    let : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
    (∀ x ∈ U, ContinuousAt F x) →
    (∀ x ∈ U, JointSmooth (fun t => (F t).val.val) x) →
    (∀ V : Set (Fin d → ℝ), V ⊆ U → IsOpen V → IsOpen (F '' V)) →
    (∀ a b : ↥S, ∃ T : ↥S ≃ₜ ↥S, T a = b ∧ Relabel T ∧ Relabel T.symm) →
    HasEmbeddedCharts S := by
  let : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
  refine fun hC hF hO hT => ?_
  let obs (a : ↥S) := readForm a.val
  let R (f : (Fin d → ℝ) → ↥S) (x : Fin d → ℝ) :=
    ContinuousAt f x ∧ JointSmooth (fun t => (f t).val.val) x
  have hsep : Function.Injective obs := by
    intro a b he
    exact Subtype.ext (readForm_injective he)
  have hscalar : ∀ (f : (Fin d → ℝ) → ↥S) (x : Fin d → ℝ), R f x →
      ∀ i, ContDiffAt ℝ ∞ (fun t => obs (f t) i) x := by
    intro f x h i
    exact sample (f := fun t => (f t).val) h.2 i
  have hpre : ∀ (f : (Fin d → ℝ) → ↥S) (l : (Fin d → ℝ) → (Fin d → ℝ))
      (x : Fin d → ℝ), R f (l x) → ContDiffAt ℝ ∞ l x → R (f ∘ l) x := by
    intro f l x hf hl
    exact ⟨hf.1.comp hl.continuousAt,precomp hf.2 hl⟩
  obtain ⟨M,V,σ,H,q,hV,hVn,hVi,hσ,hH,hq,he⟩ :=
    localGraph obs hsep R hscalar hpre ho hn F
      (fun t ht => ⟨hC t ht,hF t ht⟩) hO
  obtain ⟨v,hv⟩ := hVn
  refine ⟨d,M,?_⟩
  intro a
  obtain ⟨T,hTa,hTf,hTb⟩ := hT (H (σ v)) a
  obtain ⟨q',hq',he'⟩ := translatedCoordinates hTb q hq
  refine ⟨V,T ∘ (H ∘ σ),q',hV,?_,⟨v,hv,hTa⟩,?_,?_,hq',
    q'.continuous.comp (continuousRead w0),?_,?_⟩
  · rw [Set.image_comp]
    exact T.isOpenMap _ hVi
  · intro x hx
    have hc : ContinuousAt (H ∘ σ) x :=
      (hH x hx).1.comp hσ.continuous.continuousAt
    exact (T.continuous.continuousAt.comp hc).continuousWithinAt
  · intro x hx
    exact translatedSmooth (F := H ∘ σ) hTf (precomp (hH x hx).2 hσ.contDiffAt)
  · intro B _ _ p x hp
    exact smoothCoordinates q' hq' (f := fun y => readForm (p y))
      (x := x) (fun i => sample (f := p) hp i)
  · intro x hx
    change q' (readForm (T (H (σ x))).val) = x
    rw [he',T.symm_apply_apply]
    exact he x hx


end TensorSamples
open NzLean.NonlinearHarmonicMetrics.Definition55 NzLean.NonlinearHarmonicMetrics.Definition51

/-- The pullback orbit has embedded smooth charts in the topology of
Kähler representatives of the fixed real de Rham class. One open group
parameter patch suffices. Right multiplication transports the resulting
chart and its finite family of scalar observations over the orbit. -/
theorem pullOrbitCharts (Y : ComplexManifold) [CompactSpace Y.carrier]
    (G : Subgroup (Diffeos Y)) (_hsub : (G : Set _) ⊆ autZero Y) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    letI : TopologicalSpace (Diffeos Y) := ClosedAutomorphismSubgroupInDiff.smoothTopology Y
    ∀ [IsTopologicalGroup ↥G] (w0 : Y.carrier → Bil Y.model), IsKahler w0 →
      letI : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
      ∀ a : ↥G → ↥(H0 w0), (∀ g, (a g).val = pullTwo w0 g.val.val) →
      Continuous a → IsOpenMap (fun g => (⟨a g,g,rfl⟩ : ↥(Set.range a))) →
      ∀ (d : ℕ) (s : (Fin d → ℝ) → ↥G) (U : Set (Fin d → ℝ)),
      IsOpen U → U.Nonempty → Continuous s →
      ContMDiff (𝓘(ℝ,Fin d → ℝ).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,Y.model) ∞
        (fun z : (Fin d → ℝ) × Y.carrier => (s z.1).val.val z.2) →
      (∀ V ⊆ U, IsOpen V → IsOpen (s '' V)) →
      HasEmbeddedCharts (Set.range a) := by
  let : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  let : TopologicalSpace (Diffeos Y) := ClosedAutomorphismSubgroupInDiff.smoothTopology Y
  let : IsScalarTower ℝ ℂ Y.model := by
    constructor
    intro t b v
    rw [Algebra.smul_def t b]
    exact mul_smul (algebraMap ℝ ℂ t) b v
  let : FiniteDimensional ℝ Y.model := FiniteDimensional.trans ℝ ℂ Y.model
  let : IsManifold 𝓘(ℂ,Y.model) ⊤ Y.carrier := Y.smoothAtlas
  let : IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier :=
    Submersion.underlyingRealManifold (E := Y.model) (X := Y.carrier)
  refine fun _ w0 hw0 => ?_
  let : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
  refine fun a ha hc ho d s U hU hn hs hs' hso => ?_
  let S := Set.range a
  let p : ↥G → ↥S := fun g => ⟨a g,g,rfl⟩
  have hp : Continuous p := hc.subtype_mk _
  have hsur : Function.Surjective p := by
    rintro ⟨_,g,rfl⟩
    exact ⟨g,rfl⟩
  have hsm (g : ↥G) :
      ContMDiff 𝓘(ℝ,Y.model) 𝓘(ℝ,Y.model) ∞ (fun x => g.val.val x) := by
    have h : RealDiffeomorphism Y Y g.val.val := g.val.property
    exact h.1
  refine assemble (S := S) hU hn (p ∘ s) ?_ ?_ ?_ ?_
  · intro x _
    exact (hp.comp hs).continuousAt
  · intro x _
    have hw : JointSmooth (fun _ : Fin d → ℝ => w0) x := by
      intro b z hz
      exact (hw0.1.2 b z hz).1.comp (x,z) contDiffAt_snd
    change JointSmooth (fun t => (a (s t)).val) x
    simp only [ha]
    exact joint_pull (f := fun t y => (s t).val.val y) hw (fun t => hsm (s t)) hs'
  · intro V hV hVo
    rw [Set.image_comp]
    exact ho _ (hso _ hV hVo)
  · have hmul (h g : ↥G) : (p (h*g)).val.val = pullTwo (p h).val.val g.val.val := by
      change (a (h*g)).val = pullTwo (a h).val g.val.val
      rw [ha,ha]
      exact pull_comp w0 (hsm g) (hsm h)
    have hrep (g : ↥G) (u : ↥S) :
        ∃ v : ↥S, v.val.val = pullTwo u.val.val g.val.val := by
      obtain ⟨h,rfl⟩ := hsur u
      exact ⟨p (h*g),hmul h g⟩
    choose T hT using hrep
    have ht (g h : ↥G) : T g (p h) = p (h*g) := by
      exact Subtype.ext (Subtype.ext ((hT g (p h)).trans (hmul h g).symm))
    have hct (g : ↥G) : Continuous (T g) := by
      apply continuous_def.mpr
      intro V hV
      have he : T g ⁻¹' V = p '' ((fun h => p (h*g)) ⁻¹' V) := by
        ext u
        constructor
        · intro hu
          obtain ⟨h,rfl⟩ := hsur u
          exact ⟨h,by change p (h*g) ∈ V;rw [← ht];exact hu,rfl⟩
        · rintro ⟨h,hh,rfl⟩
          change T g (p h) ∈ V
          rw [ht]
          exact hh
      rw [he]
      exact ho _ (hV.preimage (hp.comp (continuous_id.mul continuous_const)))
    have hrel (g : ↥G) : Relabel (T g) := ⟨_,hsm g,hT g⟩
    intro u v
    obtain ⟨a',rfl⟩ := hsur u
    obtain ⟨b',rfl⟩ := hsur v
    let g := a'⁻¹ * b'
    let e : ↥S ≃ₜ ↥S :=
      { toFun := T g
        invFun := T g⁻¹
        left_inv := by
          intro u
          obtain ⟨h,rfl⟩ := hsur u
          rw [ht,ht,mul_inv_cancel_right]
        right_inv := by
          intro u
          obtain ⟨h,rfl⟩ := hsur u
          rw [ht,ht,inv_mul_cancel_right]
        continuous_toFun := hct g
        continuous_invFun := hct g⁻¹ }
    refine ⟨e,?_,hrel g,hrel g⁻¹⟩
    change T g (p a') = p b'
    rw [ht]
    simp [g]

end ComplexFiberBundle.Geometry.Mabuchi
end
