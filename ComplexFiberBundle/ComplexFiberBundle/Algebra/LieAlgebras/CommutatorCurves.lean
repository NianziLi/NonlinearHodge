import ComplexFiberBundle.Algebra.LieAlgebras.MatrixLieCharts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.Basic

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, Lemma 3.23.
The span of commutator velocities contains all brackets. A finite basis
supplies a product map with the prescribed differential. Curves are
retained in the original group, including when the representation has
a nontrivial discrete kernel.
-/

noncomputable section

open Set Filter NormedSpace
open scoped Topology ContDiff

set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieAlgebras.MatrixLie

variable {G : Type*} [Group G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- Algebraic subgroup generation in the paper's commutator convention. -/
abbrev words (G : Type*) [Group G] : Subgroup G :=
  Subgroup.closure {c : G | ∃ a b : G, a * b * a⁻¹ * b⁻¹ = c}

theorem word_mem (a b : G) : a * b * a⁻¹ * b⁻¹ ∈ words G :=
  Subgroup.subset_closure ⟨a,b,rfl⟩

theorem map_words {H : Type*} [Group H] (f : G →* H) (g : G)
    (hg : g ∈ words G) : f g ∈ words H := by
  have h : words G ≤ (words H).comap f := by
    unfold words
    rw [Subgroup.closure_le]
    rintro _ ⟨a,b,rfl⟩
    change f (a*b*a⁻¹*b⁻¹) ∈ words H
    rw [map_mul,map_mul,map_mul,map_inv,map_inv]
    exact word_mem _ _
  exact h hg

theorem words_le_of_central_factors (H : Subgroup G)
    (h : ∀ g : G, ∃ z d : G, (∀ a, Commute z a) ∧ d ∈ H ∧ z * d = g) :
    words G ≤ H := by
  have drop (z x y : G) (hz : ∀ a, Commute z a) :
      (z*x)*y*(z*x)⁻¹*y⁻¹ = x*y*x⁻¹*y⁻¹ := by
    rw [mul_inv_rev,← mul_assoc (z*x*y) x⁻¹ z⁻¹,
      mul_assoc z x y,mul_assoc z (x*y) x⁻¹,(hz (x*y*x⁻¹)).eq,
      mul_assoc (x*y*x⁻¹) z z⁻¹,mul_inv_cancel,mul_one]
  have swap (x y : G) : x*y*x⁻¹*y⁻¹ = (y*x*y⁻¹*x⁻¹)⁻¹ := by
    simp only [mul_inv_rev,inv_inv,mul_assoc]
  unfold words
  rw [Subgroup.closure_le]
  rintro _ ⟨x,y,rfl⟩
  obtain ⟨z,a,hz,ha,rfl⟩ := h x
  obtain ⟨w,b,hw,hb,rfl⟩ := h y
  rw [drop z a (w*b) hz,swap a (w*b),drop w b a hw,← swap]
  exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)

section Connected

variable [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace G]

/-- Each element of the commutator subgroup belongs to a connected
set of words containing the identity. This also handles dimension zero. -/
theorem words_connected (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] : IsConnected (words G : Set G) := by
  have aux (x : G) (hx : x ∈ words G) :
      ∃ T : Set G, IsPreconnected T ∧ T ⊆ (words G : Set G) ∧ 1 ∈ T ∧ x ∈ T := by
    unfold words at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a,b,rfl⟩ := hx
      let f : G × G → G := fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹
      have hf : Continuous f :=
        ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv
      refine ⟨f '' univ,isPreconnected_univ.image f hf.continuousOn,?_,?_,?_⟩
      · rintro _ ⟨p,_,rfl⟩
        exact word_mem p.1 p.2
      · exact ⟨(1,1),mem_univ _,by simp [f]⟩
      · exact ⟨(a,b),mem_univ _,rfl⟩
    | one =>
      exact ⟨{1},isPreconnected_singleton,Set.singleton_subset_iff.mpr (words G).one_mem,rfl,rfl⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨S,hS,hSD,hS1,hx⟩ := ihx
      obtain ⟨T,hT,hTD,hT1,hy⟩ := ihy
      let f : G × G → G := fun p => p.1 * p.2
      refine ⟨f '' (S ×ˢ T),(hS.prod hT).image f continuous_mul.continuousOn,?_,?_,?_⟩
      · rintro _ ⟨p,hp,rfl⟩
        exact (words G).mul_mem (hSD hp.1) (hTD hp.2)
      · exact ⟨(1,1),⟨hS1,hT1⟩,one_mul _⟩
      · exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
    | inv x _ ih =>
      obtain ⟨S,hS,hSD,hS1,hx⟩ := ih
      refine ⟨(fun a : G => a⁻¹) '' S,hS.image _ continuous_inv.continuousOn,?_,?_,?_⟩
      · rintro _ ⟨a,ha,rfl⟩
        exact (words G).inv_mem (hSD ha)
      · exact ⟨1,hS1,inv_one⟩
      · exact ⟨x,hx,rfl⟩
  refine ⟨⟨1,(words G).one_mem⟩,?_⟩
  intro U W hoU hoW hsub hu hw
  rcases hsub (words G).one_mem with h1 | h1
  · obtain ⟨x,hx,hxw⟩ := hw
    obtain ⟨T,ht,hTD,ht1,hxt⟩ := aux x hx
    obtain ⟨y,hy,huw⟩ := ht U W hoU hoW (hTD.trans hsub) ⟨1,ht1,h1⟩ ⟨x,hxt,hxw⟩
    exact ⟨y,hTD hy,huw⟩
  · obtain ⟨x,hx,hxu⟩ := hu
    obtain ⟨T,ht,hTD,ht1,hxt⟩ := aux x hx
    obtain ⟨y,hy,huw⟩ := ht U W hoU hoW (hTD.trans hsub) ⟨x,hxt,hxu⟩ ⟨1,ht1,h1⟩
    exact ⟨y,hTD hy,huw⟩

private theorem all_of_nhds (K : Subgroup G) (hK : (K : Set G) ∈ 𝓝 (1 : G)) :
    ∀ x : G, x ∈ K := by
  have hloc (g : G) : ∀ᶠ x in 𝓝 g, x ∈ K ↔ g ∈ K := by
    have hc : Continuous (fun x : G => g⁻¹ * x) := continuous_const.mul continuous_id
    have ht : Tendsto (fun x : G => g⁻¹ * x) (𝓝 g) (𝓝 1) := by
      simpa only [inv_mul_cancel] using hc.tendsto g
    filter_upwards [ht hK] with x hx
    change g⁻¹ * x ∈ K at hx
    constructor
    · intro hx'
      simpa only [mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel,one_mul]
        using K.mul_mem hx' (K.inv_mem hx)
    · intro hg
      simpa only [← mul_assoc,mul_inv_cancel,one_mul] using K.mul_mem hg hx
  have ho : IsOpen (K : Set G) := isOpen_iff_mem_nhds.mpr fun g hg =>
    (hloc g).mono fun _ h => h.mpr hg
  have hco : IsOpen (K : Set G)ᶜ := isOpen_iff_mem_nhds.mpr fun g hg =>
    (hloc g).mono fun _ h hx => hg (h.mp hx)
  intro g
  by_contra hg
  have hs : (univ : Set G) ⊆ (K : Set G) ∪ (K : Set G)ᶜ := by
    intro x _
    exact Classical.em (x ∈ K)
  obtain ⟨x,_,hx,hx'⟩ := isPreconnected_univ _ _ ho hco hs
    ⟨1,mem_univ _,K.one_mem⟩ ⟨g,mem_univ _,hg⟩
  exact hx' hx

theorem words_le_of_near_central_factors (H : Subgroup G)
    (h : ∀ᶠ g in 𝓝 (1 : G), ∃ z d : G, (∀ a, Commute z a) ∧ d ∈ H ∧ z * d = g) :
    words G ≤ H := by
  let K : Subgroup G := {
    carrier := {g | ∃ z d : G, (∀ a, Commute z a) ∧ d ∈ H ∧ z * d = g}
    one_mem' := ⟨1,1,fun a => Commute.one_left a,H.one_mem,one_mul _⟩
    mul_mem' := by
      rintro _ _ ⟨z,d,hz,hd,rfl⟩ ⟨w,b,hw,hb,rfl⟩
      refine ⟨z*w,d*b,fun a => (hz a).mul_left (hw a),H.mul_mem hd hb,?_⟩
      simp only [mul_assoc]
      rw [← mul_assoc w d b,(hw d).eq,mul_assoc]
    inv_mem' := by
      rintro _ ⟨z,d,hz,hd,rfl⟩
      refine ⟨z⁻¹,d⁻¹,fun a => (hz a).inv_left,H.inv_mem hd,?_⟩
      rw [mul_inv_rev]
      exact ((hz d⁻¹).inv_left).eq }
  exact words_le_of_central_factors H (all_of_nhds K h)

end Connected

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- A velocity is realized by an actual curve in K through its identity.
The derivative is measured in the representation. -/
def velocities (ρ : G →* A) (K : Subgroup G) : Submodule ℂ A where
  carrier := {x | ∃ f : ℂ → G, f 0 = 1 ∧ (∀ t, f t ∈ K) ∧
    ContinuousAt f 0 ∧ ContDiff ℂ ∞ (fun t => ρ (f t)) ∧
    HasDerivAt (fun t => ρ (f t)) x 0}
  zero_mem' := ⟨fun _ => 1,rfl,fun _ => K.one_mem,continuousAt_const,
    contDiff_const,hasDerivAt_const (0 : ℂ) (ρ 1)⟩
  add_mem' := by
    rintro x y ⟨f,hf0,hfm,hft,hfc,hfd⟩ ⟨g,hg0,hgm,hgt,hgc,hgd⟩
    refine ⟨fun t => f t * g t,by simp only [hf0,hg0,mul_one],
      fun t => K.mul_mem (hfm t) (hgm t),hft.mul hgt,?_,?_⟩
    · simp only [map_mul]
      exact hfc.mul hgc
    · simp only [map_mul]
      exact mulAtOne hfd hgd (by simp only [hf0,map_one]) (by simp only [hg0,map_one])
  smul_mem' := by
    intro c x hx
    obtain ⟨f,hf0,hfm,hft,hfc,hfd⟩ := hx
    have hc : HasDerivAt (fun t : ℂ => t*c) c 0 := by
      simpa only [one_mul] using (hasDerivAt_id' (0 : ℂ)).mul_const c
    have hd : HasDerivAt (fun t => ρ (f t)) x ((0 : ℂ)*c) := by
      simpa only [zero_mul] using hfd
    have ht : ContinuousAt f ((0 : ℂ)*c) := by
      simpa only [zero_mul] using hft
    refine ⟨fun t => f (t*c),by simp only [zero_mul,hf0],fun t => hfm _,
      ht.tendsto.comp hc.continuousAt.tendsto,?_,?_⟩
    · have h : ContDiff ℂ ∞ (fun t : ℂ => t*c) := contDiff_id.mul contDiff_const
      exact hfc.comp h
    · exact hd.scomp 0 hc

variable [FiniteDimensional ℂ A] [CompleteSpace A]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem exp_inv (ρ : G →* A) {a : G} {x : A} (h : ρ a = exp x) :
    ρ (a⁻¹) = exp (-x) := by
  calc
    ρ (a⁻¹) = ρ (a⁻¹) * (exp x * exp (-x)) := by rw [expCancel,mul_one]
    _ = exp (-x) := by rw [← h,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

/-- The first derivative is Ad(a)Y minus Y. The second derivative
belongs to the same finite-dimensional closed velocity space. -/
theorem bracketVelocity (ρ : G →* A) (J : E →L[ℂ] A)
    (X : E → G) (h0 : X 0 = 1) (ht : ContinuousAt X 0)
    (he : ∀ v, ρ (X v) = exp (J v)) (x y : E) :
    J x * J y - J y * J x ∈ velocities ρ (words G) := by
  let a := fun t : ℂ => exp (t • J x)
  let b := fun t : ℂ => exp (t • J y)
  let ai := fun t : ℂ => exp (t • (-J x))
  let bi := fun t : ℂ => exp (t • (-J y))
  let R := fun s : ℂ => a s * J y * ai s - J y
  let W := velocities ρ (words G)
  have ha0 : a 0 = 1 := by simp only [a,zero_smul,exp_zero]
  have hb0 : b 0 = 1 := by simp only [b,zero_smul,exp_zero]
  have hai0 : ai 0 = 1 := by simp only [ai,zero_smul,exp_zero]
  have hbi0 : bi 0 = 1 := by simp only [bi,zero_smul,exp_zero]
  have hcancel (s) : a s * ai s = 1 := by
    simp only [a,ai,smul_neg,expCancel]
  have hby : ContDiff ℂ ∞ (fun t : ℂ => t • J y) :=
    contDiff_id.smul contDiff_const
  have hbiy : ContDiff ℂ ∞ (fun t : ℂ => t • (-J y)) :=
    contDiff_id.smul contDiff_const
  have hb : ContDiff ℂ ∞ b := (expSmooth (A := A)).comp hby
  have hbi : ContDiff ℂ ∞ bi := (expSmooth (A := A)).comp hbiy
  have hm (s : ℂ) : R s ∈ W := by
    let p := X (s • x)
    let q := fun t : ℂ => X (t • y)
    have hp : ρ p = exp (s • J x) := by simp only [p,he,map_smul]
    have hq (t) : ρ (q t) = exp (t • J y) := by simp only [q,he,map_smul]
    have hq0 : q 0 = 1 := by simp only [q,zero_smul,h0]
    have ht' : ContinuousAt X ((0 : ℂ) • y) := by
      rw [zero_smul]
      exact ht
    have hqt : ContinuousAt q 0 := ht'.tendsto.comp (ray y).continuousAt.tendsto
    have hfun : (fun t => ρ (p * q t * p⁻¹ * (q t)⁻¹)) =
        (fun t => a s * b t * ai s * bi t) := by
      funext t
      rw [map_mul,map_mul,map_mul,exp_inv ρ hp,exp_inv ρ (hq t),hp,hq]
      simp only [a,b,ai,bi,smul_neg]
    refine ⟨fun t => p * q t * p⁻¹ * (q t)⁻¹,?_,fun t => word_mem _ _,
      ((continuousAt_const.mul hqt).mul continuousAt_const).mul hqt.inv,?_,?_⟩
    · simp only [hq0,inv_one,mul_one,mul_inv_cancel]
    · rw [hfun]
      exact ((contDiff_const.mul hb).mul contDiff_const).mul hbi
    · rw [hfun]
      have hd : HasDerivAt b (J y) 0 := expRay _
      have hdi : HasDerivAt bi (-J y) 0 := expRay _
      have h := (((hasDerivAt_const (0 : ℂ) (a s)).fun_mul hd).fun_mul
        (hasDerivAt_const (0 : ℂ) (ai s))).fun_mul hdi
      simpa only [R,hb0,hbi0,zero_mul,mul_zero,zero_add,add_zero,mul_one,
        hcancel,one_mul,sub_eq_add_neg,add_comm] using h
  have hd : HasDerivAt R (J x * J y - J y * J x) 0 := by
    have ha : HasDerivAt a (J x) 0 := expRay _
    have hi : HasDerivAt ai (-J x) 0 := expRay _
    have h := ((ha.mul_const (J y)).fun_mul hi).sub_const (J y)
    simpa only [R,ha0,hai0,mul_one,one_mul,mul_neg,sub_eq_add_neg,add_comm] using h
  exact W.isClosed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope_zero.mp hd)
    (Eventually.of_forall fun t => W.smul_mem _ (W.sub_mem (hm _) (hm _)))

/-- Multiply the finitely many curves corresponding to a basis in a
fixed order. This works in dimension zero as well. -/
theorem coordinateProduct [FiniteDimensional ℂ E]
    (ρ : G →* A) (K : Subgroup G) (J : E →L[ℂ] A)
    (hv : ∀ v, J v ∈ velocities ρ K) :
    ∃ d : E → G, d 0 = 1 ∧ (∀ v, d v ∈ K) ∧ ContinuousAt d 0 ∧
      ContDiff ℂ ∞ (fun v => ρ (d v)) ∧ HasFDerivAt (fun v => ρ (d v)) J 0 := by
  classical
  let b := Module.finBasis ℂ E
  have aux (s : Finset (Fin (Module.finrank ℂ E))) :
      ∃ f : E → G, f 0 = 1 ∧ (∀ v, f v ∈ K) ∧ ContinuousAt f 0 ∧
        ContDiff ℂ ∞ (fun v => ρ (f v)) ∧
        ∀ v : E, HasDerivAt (fun t : ℂ => ρ (f (t • v)))
          (∑ i ∈ s, b.repr v i • J (b i)) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1,rfl,fun _ => K.one_mem,continuousAt_const,contDiff_const,?_⟩
      intro v
      rw [Finset.sum_empty]
      exact hasDerivAt_const (0 : ℂ) (ρ 1)
    | @insert i s hi ih =>
      obtain ⟨g,hg0,hgm,hgt,hgc,hgd⟩ := ih
      obtain ⟨f,hf0,hfm,hft,hfc,hfd⟩ := hv (b i)
      let c : E →L[ℂ] ℂ := (b.coord i).toContinuousLinearMap
      have ht : ContinuousAt f (c 0) := by rw [map_zero]; exact hft
      have hft' : ContinuousAt (fun v => f (c v)) 0 :=
        ht.tendsto.comp (c.continuous.tendsto 0)
      refine ⟨fun v => f (c v) * g v,?_,fun v => K.mul_mem (hfm _) (hgm _),
        hft'.mul hgt,?_,?_⟩
      · simp only [map_zero,hf0,hg0,mul_one]
      · simp only [map_mul]
        exact (hfc.comp c.contDiff).mul hgc
      · intro v
        have hc : HasDerivAt (fun t : ℂ => c (t • v)) (c v) 0 :=
          along c.hasFDerivAt (ray v) rfl
        have hd : HasDerivAt (fun t => ρ (f t)) (J (b i)) (c ((0 : ℂ) • v)) := by
          simpa only [zero_smul,map_zero] using hfd
        have hh : HasDerivAt (fun t : ℂ => ρ (f (c (t • v)))) (c v • J (b i)) 0 :=
          HasDerivAt.scomp (g₁ := fun t : ℂ => ρ (f t))
            (h := fun t : ℂ => c (t • v)) 0 hd hc
        rw [Finset.sum_insert hi]
        simp only [map_mul]
        exact mulAtOne hh (hgd v)
          (by simp only [zero_smul,map_zero,hf0,map_one])
          (by simp only [zero_smul,hg0,map_one])
  obtain ⟨d,hd0,hdm,hdt,hdc,hdd⟩ := aux Finset.univ
  refine ⟨d,hd0,hdm,hdt,hdc,ofRays hdc ?_⟩
  intro v
  have hv' : (∑ i, b.repr v i • J (b i)) = J v := by
    have hh := congrArg J (b.sum_repr v)
    rw [map_sum] at hh
    simp only [map_smul] at hh
    exact hh
  have hd := hdd v
  rw [hv'] at hd
  exact hd

end ComplexFiberBundle.Algebra.LieAlgebras.MatrixLie

end
