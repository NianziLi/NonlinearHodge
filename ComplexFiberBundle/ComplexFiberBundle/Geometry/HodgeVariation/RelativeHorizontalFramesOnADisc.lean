import ComplexFiberBundle.Analysis.ODE.ComplexFlowComposition

noncomputable section

open Set Metric
open NonlinearHodge.PaperGeometry.ComplexODE

namespace ComplexFiberBundle.Geometry.HodgeVariation

/- Li–Sheng, Nonlinear harmonic bundles, near line 2841.
   For the horizontal frame construction, solve the coordinate equation
   on the ambient parameter neighborhood before restricting to the
   analytic subspace. The autonomous field advances the disc coordinate
   and keeps all parameter coordinates fixed. -/
theorem exists_holomorphic_ode_with_parameters
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V]
    (F : (ℂ × E) × V → V) {W : Set ((ℂ × E) × V)}
    (hW : IsOpen W) (hF : DifferentiableOn ℂ F W)
    {t₀ : E} (h₀ : (((0 : ℂ), t₀), (0 : V)) ∈ W) :
    ∃ r > 0, ∃ δ > 0, ∃ w : ℂ × E → V,
      DifferentiableOn ℂ w (ball 0 r ×ˢ ball t₀ δ) ∧
      (∀ t ∈ ball t₀ δ, w (0, t) = 0) ∧
      ∀ z ∈ ball (0 : ℂ) r, ∀ t ∈ ball t₀ δ,
        ((z, t), w (z, t)) ∈ W ∧
        HasDerivAt (fun s : ℂ => w (s, t)) (F ((z, t), w (z, t))) z := by
  let X (p : (ℂ × E) × V) : (ℂ × E) × V := ((1, 0), F p)
  have hX : DifferentiableOn ℂ X W := by
    intro p hp
    exact (differentiableAt_const ((1 : ℂ), (0 : E))).differentiableWithinAt.prodMk
      (hF p hp)
  obtain ⟨ε, hε, ⟨g⟩⟩ := exists_autonomousFlow_near hW hX h₀
  let start (t : E) : (ℂ × E) × V := ((0, t), 0)
  have hstart (t : E) (ht : t ∈ ball t₀ (ε / 4)) :
      start t ∈ ball (start t₀) (ε / 4) := by
    apply mem_ball.mpr
    simpa only [start, Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
      max_eq_left dist_nonneg] using mem_ball.mp ht
  let ins (p : ℂ × E) := (p.1, start p.2)
  have dins : Differentiable ℂ ins := by
    intro p
    exact differentiableAt_fst.prodMk
      (((differentiableAt_const (0 : ℂ)).prodMk differentiableAt_snd).prodMk
        (differentiableAt_const (0 : V)))
  have maps : MapsTo ins (ball 0 g.radius ×ˢ ball t₀ (ε / 4))
      (ball 0 g.radius ×ˢ ball (start t₀) (ε / 4)) := by
    intro p hp
    exact ⟨hp.1, hstart p.2 hp.2⟩
  let w (p : ℂ × E) : V := (g.value (ins p)).2
  refine ⟨g.radius, g.radius_pos, ε / 4, by positivity, w, ?_, ?_, ?_⟩
  · exact (g.holomorphic.comp dins.differentiableOn maps).snd
  · intro t ht
    exact congrArg Prod.snd (g.initial (start t) (hstart t ht))
  intro z hz t ht
  let P := ContinuousLinearMap.fst ℂ (ℂ × E) V
  let Q := ContinuousLinearMap.snd ℂ (ℂ × E) V
  have base : (g.value (z, start t)).1 = (z, t) := by
    have eq := g.linearProjection P ((1 : ℂ), (0 : E))
      (fun _ _ => rfl) hz (hstart t ht)
    change (g.value (z, start t)).1 =
      ((0 : ℂ), t) + z • ((1 : ℂ), (0 : E)) at eq
    rw [eq]
    apply Prod.ext <;> simp
  have state : g.value (z, start t) = ((z, t), w (z, t)) :=
    Prod.ext base rfl
  have inside := g.inside z (start t) hz (hstart t ht)
  rw [state] at inside
  refine ⟨inside, ?_⟩
  have deriv := Q.hasFDerivAt.comp_hasDerivAt z
    (g.equation z (start t) hz (hstart t ht))
  change HasDerivAt (fun s : ℂ => w (s, t)) (F (g.value (z, start t))) z at deriv
  rw [state] at deriv
  exact deriv

end ComplexFiberBundle.Geometry.HodgeVariation

end


noncomputable section

open Set Metric

namespace ComplexFiberBundle.Geometry.HodgeVariation

/- Li–Sheng, §6, near line 2841, horizontal frame uniqueness after
   base change. In centered ambient coordinates let a be the tuple of
   equations of the parameter space. A derivative in their ideal is
   B(z,t)(a(t)). Integrating the coefficient matrix gives an identity
   in the ideal itself, including for a nonreduced parameter space. -/
theorem disc_difference_mem_parameter_ideal
    {E A V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FiniteDimensional ℂ A] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V]
    (a : E → A) (H : ℂ × E → V) (B : ℂ × E → A →L[ℂ] V)
    {U : Set (ℂ × E)} (hU : IsOpen U) (hB : DifferentiableOn ℂ B U)
    (hH : ∀ z t, (z, t) ∈ U →
      HasDerivAt (fun s : ℂ => H (s, t)) (B (z, t) (a t)) z)
    {t₀ : E} (h₀ : ((0 : ℂ), t₀) ∈ U) :
    ∃ r > 0, ∃ δ > 0, ∃ C : ℂ × E → A →L[ℂ] V,
      DifferentiableOn ℂ C (ball 0 r ×ˢ ball t₀ δ) ∧
      (∀ t ∈ ball t₀ δ, C (0, t) = 0) ∧
      ∀ z ∈ ball (0 : ℂ) r, ∀ t ∈ ball t₀ δ,
        (z, t) ∈ U ∧ H (z, t) - H (0, t) = C (z, t) (a t) := by
  let W : Set ((ℂ × E) × (A →L[ℂ] V)) := Prod.fst ⁻¹' U
  let F : (ℂ × E) × (A →L[ℂ] V) → (A →L[ℂ] V) := B ∘ Prod.fst
  have hW : IsOpen W := hU.preimage continuous_fst
  have hF : DifferentiableOn ℂ F W :=
    hB.comp differentiableOn_fst (fun _ hp => hp)
  obtain ⟨r, hr, δ, hδ, C, hC, hinit, hsol⟩ :=
    exists_holomorphic_ode_with_parameters F hW hF (t₀ := t₀) h₀
  refine ⟨r, hr, δ, hδ, C, hC, hinit, ?_⟩
  intro z hz t ht
  refine ⟨(hsol z hz t ht).1, ?_⟩
  let ev : (A →L[ℂ] V) →L[ℂ] V := ContinuousLinearMap.apply ℂ V (a t)
  let f (s : ℂ) := H (s, t) - C (s, t) (a t)
  have df (s : ℂ) (hs : s ∈ ball (0 : ℂ) r) : HasDerivAt f 0 s := by
    obtain ⟨hin, dC⟩ := hsol s hs t ht
    have d : HasDerivAt (fun x : ℂ => C (x, t) (a t)) (B (s, t) (a t)) s :=
      ev.hasFDerivAt.comp_hasDerivAt s dC
    have diff := (hH s t hin).sub d
    rw [sub_self] at diff
    exact diff
  have eq : f z = f 0 :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun s hs => (df s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (df s hs).deriv) hz (mem_ball_self hr)
  change H (z, t) - C (z, t) (a t) = H (0, t) - C (0, t) (a t) at eq
  rw [hinit t ht, zero_apply, sub_zero] at eq
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp eq).trans (add_comm _ _))

end ComplexFiberBundle.Geometry.HodgeVariation

end


noncomputable section

open Set Filter Metric
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation

/- Li–Sheng, §6, near line 2841. Equality of ambient representatives
   means equality modulo the defining equations as holomorphic germs.
   Keeping the coefficients of the equations retains nilpotent information. -/
section IdealGerms

variable {X Y A V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

def AnalyticIdealEq (a : X → A) (x : X) (f g : X → V) : Prop :=
  ∃ B : X → A →L[ℂ] V, ∀ᶠ y in 𝓝 x,
    DifferentiableAt ℂ B y ∧ f y - g y = B y (a y)

variable {a : X → A} {x : X} {f g k : X → V}

theorem AnalyticIdealEq.refl (a : X → A) (x : X) (f : X → V) :
    AnalyticIdealEq a x f f := by
  refine ⟨fun _ => 0, Eventually.of_forall fun y => ?_⟩
  exact ⟨differentiableAt_const _, by simp⟩

theorem AnalyticIdealEq.symm (h : AnalyticIdealEq a x f g) :
    AnalyticIdealEq a x g f := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun y => -B y, ?_⟩
  filter_upwards [hB] with y hy
  exact ⟨hy.1.neg, by rw [neg_apply, ← hy.2, neg_sub]⟩

theorem AnalyticIdealEq.trans (h : AnalyticIdealEq a x f g)
    (h' : AnalyticIdealEq a x g k) : AnalyticIdealEq a x f k := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨C, hC⟩ := h'
  refine ⟨fun y => B y + C y, ?_⟩
  filter_upwards [hB, hC] with y hy hy'
  refine ⟨hy.1.add hy'.1, ?_⟩
  rw [add_apply, ← hy.2, ← hy'.2, sub_add_sub_cancel]

theorem AnalyticIdealEq.near (h : AnalyticIdealEq a x f g) :
    ∀ᶠ y in 𝓝 x, AnalyticIdealEq a y f g := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨U, hsub, hU, hx⟩ := _root_.mem_nhds_iff.mp hB
  filter_upwards [hU.mem_nhds hx] with y hy
  exact ⟨B, mem_of_superset (hU.mem_nhds hy) hsub⟩

theorem AnalyticIdealEq.precomp (h : AnalyticIdealEq a x f g)
    (φ : Y → X) (hφ : Differentiable ℂ φ) {y : Y} (he : φ y = x) :
    AnalyticIdealEq (a ∘ φ) y (f ∘ φ) (g ∘ φ) := by
  subst x
  obtain ⟨B, hB⟩ := h
  refine ⟨B ∘ φ, ?_⟩
  filter_upwards [(hφ y).continuousAt.eventually hB] with z hz
  exact ⟨hz.1.comp z (hφ z), hz.2⟩

end IdealGerms

section DiscGerms

variable {E A V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- Translate the ambient integration argument to any point of the disc.
    The conclusion is an equality of joint germs, before taking slices. -/
theorem disc_germ_eq_center_mod_parameter_ideal
    (a : E → A) (H : ℂ × E → V) (z : ℂ) (t : E)
    (h : ∃ B : ℂ × E → A →L[ℂ] V, ∀ᶠ p in 𝓝 (z,t),
      DifferentiableAt ℂ B p ∧
      HasDerivAt (fun s : ℂ => H (s,p.2)) (B p (a p.2)) p.1) :
    AnalyticIdealEq (fun p : ℂ × E => a p.2) (z,t) H
      (fun p => H (z,p.2)) := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨U,hsub,hU,hu⟩ := _root_.mem_nhds_iff.mp hB
  let τ (p : ℂ × E) := (z + p.1,p.2)
  let σ (p : ℂ × E) := (p.1 - z,p.2)
  have dτ : Differentiable ℂ τ := fun p =>
    ((differentiableAt_const z).add differentiableAt_fst).prodMk differentiableAt_snd
  have dσ : Differentiable ℂ σ := fun p =>
    (differentiableAt_fst.sub (differentiableAt_const z)).prodMk differentiableAt_snd
  have oW : IsOpen (τ ⁻¹' U) := hU.preimage dτ.continuous
  have hzero : ((0 : ℂ),t) ∈ τ ⁻¹' U := by
    change (z + 0,t) ∈ U
    rwa [add_zero]
  have dB : DifferentiableOn ℂ (B ∘ τ) (τ ⁻¹' U) := by
    intro p hp
    exact ((hsub hp).1.comp p (dτ p)).differentiableWithinAt
  have dH : ∀ x u, (x,u) ∈ τ ⁻¹' U →
      HasDerivAt (fun s : ℂ => (H ∘ τ) (s,u))
        ((B ∘ τ) (x,u) (a u)) x := by
    intro x u hp
    have d : HasDerivAt (fun s : ℂ => H (s,u)) (B (τ (x,u)) (a u)) (z+x) :=
      (hsub hp).2
    have line : HasDerivAt (fun s : ℂ => z + s) 1 x :=
      (hasDerivAt_id' x).const_add z
    have e := d.scomp x line
    rw [one_smul] at e
    exact e
  obtain ⟨r,hr,δ,hδ,C,hC,_,hsol⟩ :=
    disc_difference_mem_parameter_ideal a (H ∘ τ) (B ∘ τ) oW dB dH hzero
  have oP : IsOpen (ball (0 : ℂ) r ×ˢ ball t δ) := isOpen_ball.prod isOpen_ball
  have hσ : σ (z,t) ∈ ball (0 : ℂ) r ×ˢ ball t δ := by
    change (z-z,t) ∈ ball (0 : ℂ) r ×ˢ ball t δ
    rw [sub_self]
    exact ⟨mem_ball_self hr,mem_ball_self hδ⟩
  refine ⟨C ∘ σ, ?_⟩
  filter_upwards [(dσ (z,t)).continuousAt (oP.mem_nhds hσ)] with p hp
  refine ⟨(hC.differentiableAt (oP.mem_nhds hp)).comp p (dσ p), ?_⟩
  have eq := (hsol (p.1-z) hp.1 p.2 hp.2).2
  change H (z + (p.1-z),p.2) - H (z+0,p.2) = C (p.1-z,p.2) (a p.2) at eq
  rw [add_sub_cancel,add_zero,Prod.mk.eta] at eq
  exact eq

/-- Local ambient lifts may differ on overlaps. Their slice germs agree
    modulo the parameter equations. Integration and connectedness identify
    every joint germ with the pullback of the initial slice germ. -/
theorem disc_germs_constant_mod_parameter_ideal
    (a : E → A) (t : E) (H : ℂ → ℂ × E → V)
    {D : Set ℂ} (oD : IsOpen D) (cD : IsPreconnected D) (h0 : 0 ∈ D)
    (overlap : ∀ z ∈ D, ∀ᶠ s in 𝓝 z,
      AnalyticIdealEq (fun p : ℂ × E => a p.2) (s,t) (H s) (H z))
    (vertical : ∀ z ∈ D, ∃ B : ℂ × E → A →L[ℂ] V, ∀ᶠ p in 𝓝 (z,t),
      DifferentiableAt ℂ B p ∧
      HasDerivAt (fun s : ℂ => H z (s,p.2)) (B p (a p.2)) p.1) :
    ∀ z ∈ D, AnalyticIdealEq (fun p : ℂ × E => a p.2) (z,t) (H z)
      (fun p => H 0 (0,p.2)) := by
  let S (z : ℂ) (u : E) := H z (z,u)
  have joint (z : ℂ) (hz : z ∈ D) :=
    disc_germ_eq_center_mod_parameter_ideal a (H z) z t (vertical z hz)
  have localEq (z : ℂ) (hz : z ∈ D) :
      ∀ᶠ s in 𝓝 z, AnalyticIdealEq a t (S s) (S z) := by
    have line : Continuous (fun s : ℂ => (s,t)) := continuous_id.prodMk continuous_const
    have near := (line.continuousAt (x := z)).eventually (joint z hz).near
    filter_upwards [overlap z hz, near] with s hs hs'
    have inc : Differentiable ℂ (fun u : E => (s,u)) := fun u =>
      (differentiableAt_const s).prodMk differentiableAt_id
    exact (hs.trans hs').precomp (fun u : E => (s,u)) inc (y := t) rfl
  let P (z : ℂ) := AnalyticIdealEq a t (S z) (S 0)
  have pos : IsOpen {z | z ∈ D ∧ P z} := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    filter_upwards [oD.mem_nhds hz.1, localEq z hz.1] with s hs hsz
    exact ⟨hs,hsz.trans hz.2⟩
  have neg : IsOpen {z | z ∈ D ∧ ¬P z} := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    filter_upwards [oD.mem_nhds hz.1, localEq z hz.1] with s hs hsz
    exact ⟨hs,fun h => hz.2 (hsz.symm.trans h)⟩
  have cover : D ⊆ {z | z ∈ D ∧ P z} ∪ {z | z ∈ D ∧ ¬P z} := by
    intro z hz
    by_cases h : P z
    · exact Or.inl ⟨hz,h⟩
    · exact Or.inr ⟨hz,h⟩
  have allEq (z : ℂ) (hz : z ∈ D) : P z := by
    by_contra hn
    have p0 : P 0 := AnalyticIdealEq.refl a t (S 0)
    obtain ⟨y,_,hy,hy'⟩ := cD _ _ pos neg cover
      ⟨0,h0,h0,p0⟩ ⟨z,hz,hz,hn⟩
    exact hy'.2 hy.2
  intro z hz
  have slice : AnalyticIdealEq a t (S z) (S 0) := allEq z hz
  exact (joint z hz).trans
    (slice.precomp Prod.snd differentiable_snd (y := (z,t)) rfl)

end DiscGerms

end ComplexFiberBundle.Geometry.HodgeVariation

end


noncomputable section

open Set Filter
open scoped Topology ContDiff
open NonlinearHodge NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.HodgeVariation

/- Li–Sheng, §6, near line 2841. For holomorphic base change on
   possibly nonreduced parameter spaces, the composition of local
   ambient lifts must be independent of both representatives modulo
   the defining ideals. The line between two equivalent lifts stays
   at the same point over the distinguished parameter. Applying the
   disc integration lemma along this line proves postcomposition. -/
namespace AnalyticIdealEq

variable {X Y A B V W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  {a : X → A} {b : Y → B} {x : X} {y : Y} {f g : X → V}

theorem eq_at (h : AnalyticIdealEq a x f g) (ha : a x = 0) :
    f x = g x := by
  obtain ⟨C,hC⟩ := h
  apply sub_eq_zero.mp
  rw [hC.self_of_nhds.2,ha,map_zero]

/-- Pullback by a local ambient lift carrying the target equations
    into the source ideal. -/
theorem pullback (h : AnalyticIdealEq a x f g)
    (q : Y → X) (hy : q y = x)
    (hq : ∀ᶠ u in 𝓝 y, DifferentiableAt ℂ q u)
    (he : AnalyticIdealEq b y (a ∘ q) (fun _ => 0)) :
    AnalyticIdealEq b y (f ∘ q) (g ∘ q) := by
  subst x
  obtain ⟨C,hC⟩ := h
  obtain ⟨K,hK⟩ := he
  refine ⟨fun u => (C (q u)).comp (K u), ?_⟩
  filter_upwards [hq,hK,hq.self_of_nhds.continuousAt.eventually hC] with u du ku cu
  refine ⟨(cu.1.comp u du).clm_comp ku.1, ?_⟩
  have e : a (q u) = K u (b u) := by
    simpa only [Function.comp_apply,sub_zero] using ku.2
  change f (q u) - g (q u) = C (q u) (K u (b u))
  rw [cu.2,e]

/-- Holomorphic changes of coordinates preserve equality modulo the
    full parameter ideal, including its nilpotent information. -/
theorem postcomp [FiniteDimensional ℂ X] [FiniteDimensional ℂ A]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (h : AnalyticIdealEq a x f g) (ha : a x = 0)
    (hf : ∀ᶠ u in 𝓝 x, DifferentiableAt ℂ f u)
    (hg : ∀ᶠ u in 𝓝 x, DifferentiableAt ℂ g u)
    (Φ : V → W) (hΦ : ∀ᶠ v in 𝓝 (g x), DifferentiableAt ℂ Φ v) :
    AnalyticIdealEq a x (Φ ∘ f) (Φ ∘ g) := by
  have hx := h.eq_at ha
  obtain ⟨C,hC⟩ := h
  obtain ⟨U,hsub,oU,hU⟩ := _root_.mem_nhds_iff.mp hΦ
  have dΦ (v : V) (hv : v ∈ U) : DifferentiableAt ℂ Φ v := hsub hv
  have dOn : DifferentiableOn ℂ Φ U :=
    fun v hv => (dΦ v hv).differentiableWithinAt
  have smooth := MultiComplexRegularity.differentiableOn_contDiffOn_complex oU dOn
  let L (p : ℂ × X) := g p.2 + p.1 • (f p.2 - g p.2)
  let H (p : ℂ × X) := Φ (L p)
  have vertical (s : ℂ) :
      ∃ K : ℂ × X → A →L[ℂ] W, ∀ᶠ p in 𝓝 (s,x),
        DifferentiableAt ℂ K p ∧
        HasDerivAt (fun r : ℂ => H (r,p.2)) (K p (a p.2)) p.1 := by
    refine ⟨fun p => (fderiv ℂ Φ (L p)).comp (C p.2), ?_⟩
    have sndc : ContinuousAt (fun p : ℂ × X => p.2) (s,x) := continuousAt_snd
    have dL : ∀ᶠ p in 𝓝 (s,x), DifferentiableAt ℂ L p := by
      filter_upwards [sndc.eventually hf,sndc.eventually hg] with p df dg
      exact (dg.comp p differentiableAt_snd).add
        (differentiableAt_fst.smul ((df.sub dg).comp p differentiableAt_snd))
    have inside : L (s,x) ∈ U := by
      simpa only [L,hx,sub_self,smul_zero,add_zero] using hU
    have nearU : ∀ᶠ p in 𝓝 (s,x), L p ∈ U :=
      dL.self_of_nhds.continuousAt (oU.mem_nhds inside)
    filter_upwards [dL,nearU,sndc.eventually hC] with p dp hp cp
    have d1 : ContDiffAt ℂ 1 (fderiv ℂ Φ) (L p) :=
      (smooth.contDiffAt (oU.mem_nhds hp)).fderiv_right
        (WithTop.coe_le_coe.mpr (le_top : (1 + 1 : ℕ∞) ≤ ⊤))
    have d2 : DifferentiableAt ℂ (fderiv ℂ Φ) (L p) :=
      d1.differentiableAt one_ne_zero
    refine ⟨(d2.comp p dp).clm_comp (cp.1.comp p differentiableAt_snd), ?_⟩
    have line : HasDerivAt (fun r : ℂ => L (r,p.2)) (C p.2 (a p.2)) p.1 := by
      rw [← cp.2]
      simpa only [L,one_smul] using
        ((hasDerivAt_id' p.1).smul_const (f p.2 - g p.2)).const_add (g p.2)
    exact (dΦ (L p) hp).hasFDerivAt.comp_hasDerivAt p.1 line
  have joint := disc_germs_constant_mod_parameter_ideal a x (fun _ => H)
    (D := univ) isOpen_univ isPreconnected_univ (mem_univ _)
    (fun _ _ => Eventually.of_forall fun _ => AnalyticIdealEq.refl _ _ _)
    (fun s _ => vertical s) 1 (mem_univ _)
  have inc : Differentiable ℂ (fun u : X => ((1 : ℂ),u)) :=
    fun u => (differentiableAt_const (1 : ℂ)).prodMk differentiableAt_id
  have endpoints : AnalyticIdealEq a x (fun u => H (1,u)) (fun u => H (0,u)) :=
    joint.precomp (fun u : X => ((1 : ℂ),u)) inc (y := x) rfl
  simpa only [H,L,one_smul,zero_smul,add_zero,add_sub_cancel,Function.comp_def]
    using endpoints

/-- Composition of analytic-space germs is independent of the chosen
    representatives of both the map and the section being pulled back. -/
theorem comp [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    (h : AnalyticIdealEq a x f g) {q q' : Y → X}
    (e : AnalyticIdealEq b y q q') (hb : b y = 0) (hy : q y = x)
    (hq : ∀ᶠ u in 𝓝 y, DifferentiableAt ℂ q u)
    (hq' : ∀ᶠ u in 𝓝 y, DifferentiableAt ℂ q' u)
    (he : AnalyticIdealEq b y (a ∘ q) (fun _ => 0))
    (hg : ∀ᶠ v in 𝓝 x, DifferentiableAt ℂ g v) :
    AnalyticIdealEq b y (f ∘ q) (g ∘ q') := by
  have hy' : q' y = x := (e.eq_at hb).symm.trans hy
  have hg' : ∀ᶠ v in 𝓝 (q' y), DifferentiableAt ℂ g v := by
    rw [hy']
    exact hg
  exact (h.pullback q hy hq he).trans (e.postcomp hb hq hq' g hg')

end AnalyticIdealEq

end ComplexFiberBundle.Geometry.HodgeVariation

end


noncomputable section

open Set Filter Metric
open scoped Topology ContDiff
open NonlinearHodge NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.HodgeVariation

/- Li–Sheng, §6, near line 2841. In a chart centered at the group
   identity, differentiate multiplication in its first argument to
   obtain the right-invariant equation. Right translation back to
   the identity recovers the prescribed logarithmic derivative. -/
section RightLogEquation

variable {G V E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

def groupProductInChart (e : OpenPartialHomeomorph G V) (p : V × V) : V :=
  e (e.symm p.1 * e.symm p.2)

omit [FiniteDimensional ℂ V] in
/-- The differential of right translation by the inverse cancels
    the differential of right translation by the given group element. -/
theorem hasDerivAt_right_normalized
    (e : OpenPartialHomeomorph G V) (h1 : (1 : G) ∈ e.source)
    (he : e 1 = 0) {v : V} (hv : v ∈ e.target)
    (hi : (e.symm v)⁻¹ ∈ e.source)
    (dm : DifferentiableAt ℂ (groupProductInChart e) (0,v))
    (di : DifferentiableAt ℂ (groupProductInChart e) (v,e ((e.symm v)⁻¹)))
    {x : ℂ → V} {z : ℂ} {a : V} (hx : x z = v)
    (dx : HasDerivAt x (fderiv ℂ (groupProductInChart e) (0,v) (a,0)) z) :
    HasDerivAt (fun s => e (e.symm (x s) * (e.symm v)⁻¹)) a z := by
  let m := groupProductInChart e
  let k := e ((e.symm v)⁻¹)
  let B (u : V) := m (u,k)
  have ez : (0 : V) ∈ e.target := by
    rw [← he]
    exact e.map_source h1
  have e0 : e.symm 0 = (1 : G) := by
    rw [← he,e.left_inv h1]
  let j (u : V) := (u,k)
  have dj : DifferentiableAt ℂ j v :=
    differentiableAt_id.prodMk (differentiableAt_const k)
  have di' : DifferentiableAt ℂ m (j v) := di
  have db : DifferentiableAt ℂ B v := by
    have d := di'.comp v dj
    exact d
  have line : HasDerivAt (fun s : ℂ => s • a) a 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℂ)).smul_const a
  have pair : HasDerivAt (fun s : ℂ => (s • a,v)) (a,(0 : V)) 0 :=
    line.prodMk (hasDerivAt_const (0 : ℂ) v)
  have dm' : DifferentiableAt ℂ m ((0 : ℂ) • a,v) := by
    rw [zero_smul]
    exact dm
  have path : HasDerivAt (fun s : ℂ => m (s • a,v))
      (fderiv ℂ m (0,v) (a,0)) 0 := by
    simpa only [Function.comp_def,zero_smul] using
      dm'.hasFDerivAt.comp_hasDerivAt (0 : ℂ) pair
  have center : m ((0 : ℂ) • a,v) = v := by
    change e (e.symm ((0 : ℂ) • a) * e.symm v) = v
    rw [zero_smul,e0,one_mul,e.right_inv hv]
  have invpath : (fun s : ℂ => B (m (s • a,v))) =ᶠ[𝓝 0]
      (fun s : ℂ => s • a) := by
    have hz : (0 : ℂ) • a ∈ e.target := by
      rw [zero_smul]
      exact ez
    let ray (s : ℂ) := s • a
    have cray : ContinuousAt ray (0 : ℂ) := line.continuousAt
    have csymm : ContinuousAt e.symm (ray 0) := e.symm.continuousAt hz
    have c : ContinuousAt (fun s : ℂ => e.symm (s • a) * e.symm v) 0 :=
      (csymm.comp cray).mul continuousAt_const
    have hs : e.symm ((0 : ℂ) • a) * e.symm v ∈ e.source := by
      rw [zero_smul,e0,one_mul]
      exact e.map_target hv
    filter_upwards [line.continuousAt (e.open_target.mem_nhds hz),
      c (e.open_source.mem_nhds hs)] with s hs₁ hs₂
    change e (e.symm (e (e.symm (s • a) * e.symm v)) *
      e.symm (e ((e.symm v)⁻¹))) = s • a
    rw [e.left_inv hs₂,e.left_inv hi,mul_assoc,mul_inv_cancel,mul_one,
      e.right_inv hs₁]
  have db' : DifferentiableAt ℂ B (m ((0 : ℂ) • a,v)) := by
    rw [center]
    exact db
  have back : HasDerivAt (fun s : ℂ => B (m (s • a,v)))
      (fderiv ℂ B v (fderiv ℂ m (0,v) (a,0))) 0 := by
    simpa only [Function.comp_def,center] using
      db'.hasFDerivAt.comp_hasDerivAt (0 : ℂ) path
  have cancel : fderiv ℂ B v (fderiv ℂ m (0,v) (a,0)) = a :=
    back.deriv.symm.trans (invpath.deriv_eq.trans line.deriv)
  have dbx : DifferentiableAt ℂ B (x z) := by
    rw [hx]
    exact db
  have out := dbx.hasFDerivAt.comp_hasDerivAt z dx
  change HasDerivAt (fun s => B (x s))
    (fderiv ℂ B (x z) (fderiv ℂ m (0,v) (a,0))) z at out
  rw [hx,cancel] at out
  change HasDerivAt (fun s => e (e.symm (x s) * e.symm (e ((e.symm v)⁻¹)))) a z at out
  rw [e.left_inv hi] at out
  exact out

/-- Solve the horizontal equation with identity initial value on an
    ambient product neighborhood. The coefficient is expressed in the
    tangent coordinates of the identity chart. The final derivative is
    computed in the right translate of that same chart, so its value
    is exactly the negative connection coefficient. -/
theorem exists_right_log_solution_with_parameters
    (e : OpenPartialHomeomorph G V) (h1 : (1 : G) ∈ e.source)
    (he : e 1 = 0)
    (hm : ∀ᶠ p in 𝓝 ((0 : V),(0 : V)),
      DifferentiableAt ℂ (groupProductInChart e) p)
    (A : ℂ × E → V) {U : Set (ℂ × E)} (oU : IsOpen U)
    (hA : DifferentiableOn ℂ A U) {t₀ : E} (h₀ : ((0 : ℂ),t₀) ∈ U) :
    ∃ r > 0, ∃ δ > 0, ∃ g : ℂ × E → G,
      (ball 0 r ×ˢ ball t₀ δ) ⊆ U ∧
      MapsTo g (ball 0 r ×ˢ ball t₀ δ) e.source ∧
      DifferentiableOn ℂ (e ∘ g) (ball 0 r ×ˢ ball t₀ δ) ∧
      (∀ t ∈ ball t₀ δ, g (0,t) = 1) ∧
      ∀ z ∈ ball (0 : ℂ) r, ∀ t ∈ ball t₀ δ,
        HasDerivAt (fun s : ℂ => e (g (s,t) * (g (z,t))⁻¹)) (-A (z,t)) z := by
  let m := groupProductInChart e
  obtain ⟨N,subN,oN,hN⟩ := _root_.mem_nhds_iff.mp hm
  have dm (p : V × V) (hp : p ∈ N) : DifferentiableAt ℂ m p := subN hp
  have dOn : DifferentiableOn ℂ m N :=
    fun p hp => (dm p hp).differentiableWithinAt
  have smooth := MultiComplexRegularity.differentiableOn_contDiffOn_complex oN dOn
  have ez : (0 : V) ∈ e.target := by
    rw [← he]
    exact e.map_source h1
  have e0 : e.symm 0 = (1 : G) := by
    rw [← he,e.left_inv h1]
  have near : ∀ᶠ v in 𝓝 (0 : V), v ∈ e.target ∧
      ((0 : V),v) ∈ N ∧ (e.symm v)⁻¹ ∈ e.source ∧
      (v,e ((e.symm v)⁻¹)) ∈ N := by
    have cj : ContinuousAt (fun v : V => ((0 : V),v)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    have ci : ContinuousAt (fun v : V => (e.symm v)⁻¹) 0 :=
      (e.symm.continuousAt ez).inv
    have hi : (e.symm (0 : V))⁻¹ ∈ e.source := by
      rw [e0,inv_one]
      exact h1
    let invChart (v : V) := (e.symm v)⁻¹
    have cinv : ContinuousAt invChart (0 : V) := ci
    have ce : ContinuousAt e (invChart 0) := e.continuousAt hi
    have ccomp := ce.comp cinv
    have ck : ContinuousAt (fun v : V => (v,e ((e.symm v)⁻¹))) 0 :=
      continuousAt_id.prodMk ccomp
    have hk : ((0 : V),e ((e.symm (0 : V))⁻¹)) ∈ N := by
      rw [e0,inv_one,he]
      exact hN
    filter_upwards [e.open_target.mem_nhds ez,cj (oN.mem_nhds hN),
      ci (e.open_source.mem_nhds hi),ck (oN.mem_nhds hk)] with v hv hj hi' hk'
    exact ⟨hv,hj,hi',hk'⟩
  obtain ⟨T,subT,oT,hT⟩ := _root_.mem_nhds_iff.mp near
  let F (p : (ℂ × E) × V) := fderiv ℂ m (0,p.2) (-A p.1,0)
  have dF : DifferentiableOn ℂ F (U ×ˢ T) := by
    intro p hp
    have hn : ((0 : V),p.2) ∈ N := (subT hp.2).2.1
    have d1 : ContDiffAt ℂ 1 (fderiv ℂ m) ((0 : V),p.2) :=
      (smooth.contDiffAt (oN.mem_nhds hn)).fderiv_right
        (WithTop.coe_le_coe.mpr (le_top : (1 + 1 : ℕ∞) ≤ ⊤))
    have d2 : DifferentiableAt ℂ (fderiv ℂ m) ((0 : V),p.2) :=
      d1.differentiableAt one_ne_zero
    have d3 : DifferentiableAt ℂ (fun q : (ℂ × E) × V =>
        fderiv ℂ m (0,q.2)) p :=
      d2.comp p ((differentiableAt_const (0 : V)).prodMk differentiableAt_snd)
    have d4 : DifferentiableAt ℂ (fun q : (ℂ × E) × V => (-A q.1,(0 : V))) p :=
      (((hA.differentiableAt (oU.mem_nhds hp.1)).comp p differentiableAt_fst).neg).prodMk
        (differentiableAt_const (0 : V))
    exact (d3.clm_apply d4).differentiableWithinAt
  obtain ⟨r,hr,δ,hδ,w,hw,init,sol⟩ :=
    exists_holomorphic_ode_with_parameters F (oU.prod oT) dF (t₀ := t₀) ⟨h₀,hT⟩
  let g := e.symm ∘ w
  have inside (p : ℂ × E) (hp : p ∈ ball 0 r ×ˢ ball t₀ δ) :
      p ∈ U ∧ w p ∈ T := (sol p.1 hp.1 p.2 hp.2).1
  have target (p : ℂ × E) (hp : p ∈ ball 0 r ×ˢ ball t₀ δ) :
      w p ∈ e.target := (subT (inside p hp).2).1
  refine ⟨r,hr,δ,hδ,g,fun p hp => (inside p hp).1,
    fun p hp => e.map_target (target p hp),?_,?_,?_⟩
  · exact hw.congr (fun p hp => e.right_inv (target p hp))
  · intro t ht
    change e.symm (w (0,t)) = 1
    rw [init t ht,e0]
  · intro z hz t ht
    obtain ⟨hin,dw⟩ := sol z hz t ht
    obtain ⟨hv,hj,hi,hk⟩ := subT hin.2
    exact hasDerivAt_right_normalized e h1 he hv hi (dm _ hj) (dm _ hk)
      (x := fun s => w (s,t)) (z := z) (a := -A (z,t)) rfl dw

end RightLogEquation

end ComplexFiberBundle.Geometry.HodgeVariation

end


noncomputable section

open Set Filter
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation

/- Li–Sheng, §6, near line 2841. A change between horizontal frames
   takes values in the group. Its local lifts need not lie in one
   identity chart. Use right translates of that chart at the values
   of the lifts, retaining equality modulo the parameter ideal. -/
section GroupGerms

variable {G V X Y A B : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

def rightChartRep (e : OpenPartialHomeomorph G V) (k : G)
    (H : X → G) (p : X) : V := e (H p * k⁻¹)

/-- A local ambient representative in the right translated chart. -/
def HolomorphicGroupLift (e : OpenPartialHomeomorph G V)
    (x : X) (H : X → G) : Prop :=
  ∀ᶠ p in 𝓝 x, H p * (H x)⁻¹ ∈ e.source ∧
    DifferentiableAt ℂ (rightChartRep e (H x) H) p

/-- Equality of group-valued germs on the subspace defined by `a`.
    The common value specifies the chart for comparing their lifts. -/
def GroupGermEq (e : OpenPartialHomeomorph G V) (a : X → A)
    (x : X) (f g : X → G) : Prop :=
  f x = g x ∧ AnalyticIdealEq a x
    (rightChartRep e (f x) f) (rightChartRep e (g x) g)

namespace GroupGermEq

variable {e : OpenPartialHomeomorph G V} {a : X → A} {b : Y → B}
  {x : X} {y : Y} {f g k : X → G}

theorem refl (e : OpenPartialHomeomorph G V) (a : X → A)
    (x : X) (f : X → G) : GroupGermEq e a x f f :=
  ⟨rfl, AnalyticIdealEq.refl _ _ _⟩

theorem symm (h : GroupGermEq e a x f g) : GroupGermEq e a x g f :=
  ⟨h.1.symm,h.2.symm⟩

theorem trans (h : GroupGermEq e a x f g) (h' : GroupGermEq e a x g k) :
    GroupGermEq e a x f k :=
  ⟨h.1.trans h'.1,h.2.trans h'.2⟩

/-- Pullback respects changes of both ambient representatives. -/
theorem comp [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    (h : GroupGermEq e a x f g) {q q' : Y → X}
    (eq : AnalyticIdealEq b y q q') (hb : b y = 0) (hy : q y = x)
    (hq : ∀ᶠ u in 𝓝 y, DifferentiableAt ℂ q u)
    (hq' : ∀ᶠ u in 𝓝 y, DifferentiableAt ℂ q' u)
    (he : AnalyticIdealEq b y (a ∘ q) (fun _ => 0))
    (hg : HolomorphicGroupLift e x g) :
    GroupGermEq e b y (f ∘ q) (g ∘ q') := by
  have hy' : q' y = x := (eq.eq_at hb).symm.trans hy
  constructor
  · change f (q y) = g (q' y)
    rw [hy,hy',h.1]
  · change AnalyticIdealEq b y (rightChartRep e (f (q y)) f ∘ q)
      (rightChartRep e (g (q' y)) g ∘ q')
    rw [hy,hy']
    exact h.2.comp eq hb hy hq hq' he (hg.mono fun _ hu => hu.2)

end GroupGermEq

end GroupGerms

section DiscGroupGerms

variable {G V E A : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]

/-- Vanishing of the relative derivative on the analytic subspace.
    An ambient derivative may be a nonzero combination of its equations. -/
def ZeroDiscDerivative (a : E → A) (p : ℂ × E) (F : ℂ × E → V) : Prop :=
  ∃ B : ℂ × E → A →L[ℂ] V, ∀ᶠ u in 𝓝 p,
    DifferentiableAt ℂ B u ∧
    HasDerivAt (fun s : ℂ => F (s,u.2)) (B u (a u.2)) u.1

/-- At any parameter point, a holomorphic group-valued map with
    vanishing disc derivative is the pullback of its initial slice
    as a germ on the full analytic subspace. The lifts can vary with
    the disc point. First their group values are locally constant,
    so the vector-valued argument applies in the translated charts. -/
theorem disc_group_germs_constant
    (e : OpenPartialHomeomorph G V) (a : E → A) (t : E) (ht : a t = 0)
    (H : ℂ → ℂ × E → G) {D : Set ℂ}
    (oD : IsOpen D) (cD : IsPreconnected D) (h0 : 0 ∈ D)
    (hol : ∀ z ∈ D, HolomorphicGroupLift e (z,t) (H z))
    (overlap : ∀ z ∈ D, ∀ᶠ s in 𝓝 z,
      GroupGermEq e (fun p : ℂ × E => a p.2) (s,t) (H s) (H z))
    (vertical : ∀ z ∈ D, ZeroDiscDerivative a (z,t)
      (rightChartRep e (H z (z,t)) (H z))) :
    ∀ z ∈ D, GroupGermEq e (fun p : ℂ × E => a p.2) (z,t) (H z)
      (fun p => H 0 (0,p.2)) := by
  let k (z : ℂ) := H z (z,t)
  let F (z : ℂ) := rightChartRep e (k z) (H z)
  have line : Continuous (fun s : ℂ => (s,t)) :=
    continuous_id.prodMk continuous_const
  have values (z : ℂ) (hz : z ∈ D) :
      ∀ᶠ s in 𝓝 z, H z (s,t) = k z := by
    have joint := disc_germ_eq_center_mod_parameter_ideal a (F z) z t
      (vertical z hz)
    have near := (line.continuousAt (x := z)).eventually joint.near
    have inside := (line.continuousAt (x := z)).eventually (hol z hz)
    filter_upwards [near,inside] with s hs hi
    have eq : e (H z (s,t) * (k z)⁻¹) = e (k z * (k z)⁻¹) :=
      hs.eq_at ht
    have hleft : H z (s,t) * (k z)⁻¹ ∈ e.source := hi.1
    have hright : k z * (k z)⁻¹ ∈ e.source := (hol z hz).self_of_nhds.1
    have back := congrArg (fun v : V => e.symm v) eq
    rw [e.left_inv hleft,e.left_inv hright] at back
    exact mul_right_cancel back
  have locally (z : ℂ) (hz : z ∈ D) : ∀ᶠ s in 𝓝 z, k s = k z := by
    filter_upwards [overlap z hz,values z hz] with s hs hv
    exact hs.1.trans hv
  have fixed (z : ℂ) (hz : z ∈ D) : k z = k 0 := by
    have pos : IsOpen {s | s ∈ D ∧ k s = k 0} := by
      apply isOpen_iff_mem_nhds.mpr
      intro s hs
      filter_upwards [oD.mem_nhds hs.1,locally s hs.1] with u hu he
      exact ⟨hu,he.trans hs.2⟩
    have neg : IsOpen {s | s ∈ D ∧ k s ≠ k 0} := by
      apply isOpen_iff_mem_nhds.mpr
      intro s hs
      filter_upwards [oD.mem_nhds hs.1,locally s hs.1] with u hu he
      exact ⟨hu,fun h => hs.2 (he.symm.trans h)⟩
    have cover : D ⊆ {s | s ∈ D ∧ k s = k 0} ∪ {s | s ∈ D ∧ k s ≠ k 0} := by
      intro s hs
      by_cases h : k s = k 0
      · exact Or.inl ⟨hs,h⟩
      · exact Or.inr ⟨hs,h⟩
    by_contra hn
    obtain ⟨u,_,hu,hu'⟩ := cD _ _ pos neg cover
      ⟨0,h0,h0,rfl⟩ ⟨z,hz,hz,hn⟩
    exact hu'.2 hu.2
  have compat (z : ℂ) (hz : z ∈ D) : ∀ᶠ s in 𝓝 z,
      AnalyticIdealEq (fun p : ℂ × E => a p.2) (s,t) (F s) (F z) := by
    filter_upwards [overlap z hz,values z hz] with s hs hv
    have h : AnalyticIdealEq (fun p : ℂ × E => a p.2) (s,t)
        (F s) (rightChartRep e (H z (s,t)) (H z)) := hs.2
    rw [hv] at h
    exact h
  have joint := disc_germs_constant_mod_parameter_ideal a t F oD cD h0
    compat (fun z hz => vertical z hz)
  intro z hz
  exact ⟨fixed z hz,joint z hz⟩

end DiscGroupGerms

end ComplexFiberBundle.Geometry.HodgeVariation

end


noncomputable section

open Set Filter
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation

/- Li–Sheng, §6, near line 2841. Use local presentations of analytic
   spaces by finitely many equations in open subsets of complex affine
   spaces. Transition lifts and their cocycles are taken modulo the
   defining ideals. This also describes spaces with nilpotents. -/

abbrev AffineCoordinates (n : ℕ) := Fin n → ℂ

structure AnalyticPresentation (T : Type*) [TopologicalSpace T] where
  dim : T → ℕ
  count : T → ℕ
  domain : T → Set T
  open_domain : ∀ t, IsOpen (domain t)
  mem_domain : ∀ t, t ∈ domain t
  ambient : ∀ t, Set (AffineCoordinates (dim t))
  open_ambient : ∀ t, IsOpen (ambient t)
  equations : ∀ t, AffineCoordinates (dim t) → AffineCoordinates (count t)
  hol_equations : ∀ t, DifferentiableOn ℂ (equations t) (ambient t)
  coord : ∀ t, T → AffineCoordinates (dim t)
  back : ∀ t, AffineCoordinates (dim t) → T
  coord_cont : ∀ t, ContinuousOn (coord t) (domain t)
  back_cont : ∀ t, ContinuousOn (back t) {v | v ∈ ambient t ∧ equations t v = 0}
  coord_mem : ∀ t u, u ∈ domain t →
    coord t u ∈ ambient t ∧ equations t (coord t u) = 0
  back_mem : ∀ t v, v ∈ ambient t → equations t v = 0 → back t v ∈ domain t
  back_coord : ∀ t u, u ∈ domain t → back t (coord t u) = u
  coord_back : ∀ t v, v ∈ ambient t → equations t v = 0 → coord t (back t v) = v
  transition : ∀ t u, AffineCoordinates (dim u) → AffineCoordinates (dim t)
  transition_self : ∀ t, transition t t = id
  transition_hol : ∀ t u, u ∈ domain t →
    ∀ᶠ v in 𝓝 (coord u u), DifferentiableAt ℂ (transition t u) v
  transition_coord : ∀ t u, u ∈ domain t →
    ∀ᶠ v in 𝓝 u, transition t u (coord u v) = coord t v
  transition_ideal : ∀ t u, u ∈ domain t →
    AnalyticIdealEq (equations u) (coord u u)
      (equations t ∘ transition t u) (fun _ => 0)
  /-- Every change of parameter chart acts by an isomorphism of the
      analytic germs at the *same point* u. Its inverse is not the lift
      at the generally different point t. No ambient inverse is required. -/
  inverse_germ : ∀ t u, u ∈ domain t →
    ∃ r : AffineCoordinates (dim t) → AffineCoordinates (dim u),
      (∀ᶠ y in 𝓝 (coord t u), DifferentiableAt ℂ r y) ∧
      AnalyticIdealEq (equations t) (coord t u) (equations u ∘ r) (fun _ => 0) ∧
      AnalyticIdealEq (equations u) (coord u u) (r ∘ transition t u) id ∧
      AnalyticIdealEq (equations t) (coord t u) (transition t u ∘ r) id
  transition_cocycle : ∀ t u, u ∈ domain t → ∀ᶠ v in 𝓝 u,
    AnalyticIdealEq (equations v) (coord v v)
      (transition t u ∘ transition u v) (transition t v)

section Precomposition

variable {G V X Y A : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  {e : OpenPartialHomeomorph G V} {x : X} {y : Y}
  {a : X → A} {f g : X → G}

theorem HolomorphicGroupLift.precomp (h : HolomorphicGroupLift e x f)
    (φ : Y → X) (dφ : Differentiable ℂ φ) (hy : φ y = x) :
    HolomorphicGroupLift e y (f ∘ φ) := by
  subst x
  filter_upwards [(dφ y).continuousAt.eventually h] with u hu
  exact ⟨hu.1,hu.2.comp u (dφ u)⟩

theorem GroupGermEq.precomp (h : GroupGermEq e a x f g)
    (φ : Y → X) (dφ : Differentiable ℂ φ) (hy : φ y = x) :
    GroupGermEq e (a ∘ φ) y (f ∘ φ) (g ∘ φ) := by
  subst x
  exact ⟨h.1,h.2.precomp φ dφ (y := y) rfl⟩

end Precomposition

section Gauges

variable {T G V : Type*} [TopologicalSpace T] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

abbrev AnalyticPresentation.Model (X : AnalyticPresentation T) (t : T) :=
  AffineCoordinates (X.dim t)

abbrev AnalyticPresentation.center (X : AnalyticPresentation T) (t : T) :
    X.Model t := X.coord t t

/-- Local representatives of a holomorphic map to the group on the
    parameter space, with agreement in the analytic structure sheaf. -/
structure ParameterGauge (X : AnalyticPresentation T)
    (e : OpenPartialHomeomorph G V) where
  rep : ∀ t, X.Model t → G
  hol : ∀ t, HolomorphicGroupLift e (X.center t) (rep t)
  glue : ∀ t, ∀ᶠ u in 𝓝 t, GroupGermEq e (X.equations u) (X.center u)
    (rep u) (rep t ∘ X.transition t u)

/-- In a horizontal trivialization the change to another horizontal
    frame is a holomorphic group-valued map with zero disc derivative.
    Representatives may vary in both the disc and parameter charts. -/
structure ParallelGauge (X : AnalyticPresentation T)
    (e : OpenPartialHomeomorph G V) (D : Set ℂ) where
  rep : ∀ t, ℂ → ℂ × X.Model t → G
  hol : ∀ t z, z ∈ D → HolomorphicGroupLift e (z,X.center t) (rep t z)
  glue : ∀ t z, z ∈ D → ∀ᶠ p in 𝓝 (z,t),
    GroupGermEq e (fun q : ℂ × X.Model p.2 => X.equations p.2 q.2)
      (p.1,X.center p.2) (rep p.2 p.1)
      (fun q => rep t z (q.1,X.transition t p.2 q.2))
  vertical : ∀ t z, z ∈ D → ZeroDiscDerivative (X.equations t) (z,X.center t)
    (rightChartRep e (rep t z (z,X.center t)) (rep t z))

def parameterGaugeSetoid (X : AnalyticPresentation T)
    (e : OpenPartialHomeomorph G V) : Setoid (ParameterGauge X e) where
  r f g := ∀ t, GroupGermEq e (X.equations t) (X.center t) (f.rep t) (g.rep t)
  iseqv := by
    constructor
    · intro f t
      exact GroupGermEq.refl _ _ _ _
    · intro f g h t
      exact GroupGermEq.symm (h t)
    · intro f g k h h' t
      exact GroupGermEq.trans (h t) (h' t)

def parallelGaugeSetoid (X : AnalyticPresentation T)
    (e : OpenPartialHomeomorph G V) (D : Set ℂ) : Setoid (ParallelGauge X e D) where
  r f g := ∀ t z, z ∈ D →
    GroupGermEq e (fun p : ℂ × X.Model t => X.equations t p.2)
      (z,X.center t) (f.rep t z) (g.rep t z)
  iseqv := by
    constructor
    · intro f t z hz
      exact GroupGermEq.refl _ _ _ _
    · intro f g h t z hz
      exact GroupGermEq.symm (h t z hz)
    · intro f g k h h' t z hz
      exact GroupGermEq.trans (h t z hz) (h' t z hz)

variable {X : AnalyticPresentation T} {e : OpenPartialHomeomorph G V} {D : Set ℂ}

private theorem sliceDifferentiable (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] : Differentiable ℂ (fun u : E => ((0 : ℂ),u)) :=
  fun _ => (differentiableAt_const (0 : ℂ)).prodMk differentiableAt_id

def ParallelGauge.initial (F : ParallelGauge X e D) (h0 : 0 ∈ D) :
    ParameterGauge X e where
  rep t u := F.rep t 0 (0,u)
  hol t := (F.hol t 0 h0).precomp (fun u => ((0 : ℂ),u))
    (sliceDifferentiable (X.Model t)) rfl
  glue t := by
    have c : Continuous (fun u : T => ((0 : ℂ),u)) :=
      continuous_const.prodMk continuous_id
    filter_upwards [(c.continuousAt (x := t)).eventually (F.glue t 0 h0)] with u hu
    exact GroupGermEq.precomp hu (fun v => ((0 : ℂ),v))
      (sliceDifferentiable (X.Model u)) (y := X.center u) rfl

def ParameterGauge.constantExtension (F : ParameterGauge X e) (D : Set ℂ) :
    ParallelGauge X e D where
  rep t _ p := F.rep t p.2
  hol t z _ := (F.hol t).precomp Prod.snd differentiable_snd
    (y := (z,X.center t)) rfl
  glue t z _ := by
    have c : ContinuousAt (fun p : ℂ × T => p.2) (z,t) := continuousAt_snd
    filter_upwards [c.eventually (F.glue t)] with p hp
    exact GroupGermEq.precomp hp Prod.snd differentiable_snd
      (y := (p.1,X.center p.2)) rfl
  vertical t z _ := by
    refine ⟨fun _ => 0,Eventually.of_forall fun p => ?_⟩
    exact ⟨differentiableAt_const _,hasDerivAt_const p.1
      (rightChartRep e (F.rep t (X.center t)) (F.rep t) p.2)⟩

/-- Restrict the actual analytic germs, independently of their lifts. -/
def gaugeRestriction (X : AnalyticPresentation T) (e : OpenPartialHomeomorph G V)
    {D : Set ℂ} (h0 : 0 ∈ D) :
    Quotient (parallelGaugeSetoid X e D) → Quotient (parameterGaugeSetoid X e) :=
  Quotient.map (fun F : ParallelGauge X e D => F.initial h0) (by
    intro F H h t
    exact GroupGermEq.precomp (h t 0 h0) (fun u => ((0 : ℂ),u))
      (sliceDifferentiable (X.Model t)) (y := X.center t) rfl)

def gaugeExtension (X : AnalyticPresentation T) (e : OpenPartialHomeomorph G V)
    (D : Set ℂ) :
    Quotient (parameterGaugeSetoid X e) → Quotient (parallelGaugeSetoid X e D) :=
  Quotient.map (fun F : ParameterGauge X e => F.constantExtension D) (by
    intro F H h t z hz
    exact GroupGermEq.precomp (h t) Prod.snd differentiable_snd
      (y := (z,X.center t)) rfl)

variable [FiniteDimensional ℂ V]

theorem ParallelGauge.eq_initial (F : ParallelGauge X e D)
    (oD : IsOpen D) (cD : IsPreconnected D) (h0 : 0 ∈ D)
    (t : T) (z : ℂ) (hz : z ∈ D) :
    GroupGermEq e (fun p : ℂ × X.Model t => X.equations t p.2)
      (z,X.center t) (F.rep t z) (fun p => F.rep t 0 (0,p.2)) := by
  have ht : X.equations t (X.center t) = 0 :=
    (X.coord_mem t t (X.mem_domain t)).2
  have overlap (s : ℂ) (hs : s ∈ D) : ∀ᶠ r in 𝓝 s,
      GroupGermEq e (fun p : ℂ × X.Model t => X.equations t p.2)
        (r,X.center t) (F.rep t r) (F.rep t s) := by
    have c : Continuous (fun r : ℂ => (r,t)) :=
      continuous_id.prodMk continuous_const
    filter_upwards [(c.continuousAt (x := s)).eventually (F.glue t s hs)] with r hr
    have h : GroupGermEq e (fun p : ℂ × X.Model t => X.equations t p.2)
        (r,X.center t) (F.rep t r)
        (fun p => F.rep t s (p.1,X.transition t t p.2)) := hr
    rw [X.transition_self] at h
    exact h
  exact disc_group_germs_constant e (X.equations t) (X.center t) ht
    (F.rep t) oD cD h0 (F.hol t) overlap (F.vertical t) z hz

/-- The inverse restriction map in a horizontal trivialization is
    pullback along the parameter projection. Both identities hold in
    the structure sheaf, including on nonreduced parameter spaces. -/
def parallelGaugeEquiv (X : AnalyticPresentation T) (e : OpenPartialHomeomorph G V)
    {D : Set ℂ} (oD : IsOpen D) (cD : IsPreconnected D) (h0 : 0 ∈ D) :
    Quotient (parallelGaugeSetoid X e D) ≃ Quotient (parameterGaugeSetoid X e) where
  toFun := gaugeRestriction X e h0
  invFun := gaugeExtension X e D
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro F
    change Quotient.mk (parallelGaugeSetoid X e D) ((F.initial h0).constantExtension D) =
      Quotient.mk (parallelGaugeSetoid X e D) F
    apply Quotient.sound
    intro t z hz
    exact (F.eq_initial oD cD h0 t z hz).symm
  right_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro F
    change Quotient.mk (parameterGaugeSetoid X e) ((F.constantExtension D).initial h0) =
      Quotient.mk (parameterGaugeSetoid X e) F
    apply Quotient.sound
    intro t
    exact GroupGermEq.refl _ _ _ _

theorem gaugeRestriction_bijective (X : AnalyticPresentation T)
    (e : OpenPartialHomeomorph G V) {D : Set ℂ}
    (oD : IsOpen D) (cD : IsPreconnected D) (h0 : 0 ∈ D) :
    Function.Bijective (gaugeRestriction X e h0) :=
  (parallelGaugeEquiv X e oD cD h0).bijective

end Gauges

end ComplexFiberBundle.Geometry.HodgeVariation

end


noncomputable section

open Set Filter
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation

/- Li–Sheng, Nonlinear harmonic bundles, near line 2841.
   Describe base change by ambient lifts of analytic-space morphisms.
   The compatibility condition is equality in the source structure
   sheaf, so it retains the action on nilpotents. -/
structure AnalyticBaseMap {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]
    (X : AnalyticPresentation T) (Y : AnalyticPresentation S) where
  toFun : T → S
  continuous : Continuous toFun
  lift : ∀ t, X.Model t → Y.Model (toFun t)
  center : ∀ t, lift t (X.center t) = Y.center (toFun t)
  hol : ∀ t, ∀ᶠ v in 𝓝 (X.center t), DifferentiableAt ℂ (lift t) v
  coord : ∀ t, ∀ᶠ u in 𝓝 t, lift t (X.coord t u) = Y.coord (toFun t) (toFun u)
  ideal : ∀ t, AnalyticIdealEq (X.equations t) (X.center t)
    (Y.equations (toFun t) ∘ lift t) (fun _ => 0)
  glue : ∀ t, ∀ᶠ u in 𝓝 t, AnalyticIdealEq (X.equations u) (X.center u)
    (Y.transition (toFun t) (toFun u) ∘ lift u) (lift t ∘ X.transition t u)

section ChartChange

variable {G V E A W B : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  {e : OpenPartialHomeomorph G V}

/-- Compatibility of the right translates of an identity chart.
    In the chart centered at `k`, the coordinates centered at `l`
    are obtained by applying this holomorphic transition function. -/
def RightChartTransitions (e : OpenPartialHomeomorph G V) : Prop :=
  (1 : G) ∈ e.source ∧ ∀ k l g : G, g * k⁻¹ ∈ e.source → g * l⁻¹ ∈ e.source →
    ∀ᶠ v in 𝓝 (e (g * k⁻¹)),
      DifferentiableAt ℂ (fun w => e ((e.symm w * k) * l⁻¹)) v

private theorem local_comp_diff {f : E → W} {g : W → V} {x : E}
    (hf : ∀ᶠ u in 𝓝 x, DifferentiableAt ℂ f u)
    (hg : ∀ᶠ v in 𝓝 (f x), DifferentiableAt ℂ g v) :
    ∀ᶠ u in 𝓝 x, DifferentiableAt ℂ (g ∘ f) u := by
  filter_upwards [hf,hf.self_of_nhds.continuousAt.eventually hg] with u hu hv
  exact hv.comp u hu

theorem HolomorphicGroupLift.of_chart [IsTopologicalGroup G]
    (atlas : RightChartTransitions e) {x : E} {H : E → G} (k : G)
    (h : ∀ᶠ p in 𝓝 x, H p * k⁻¹ ∈ e.source ∧
      DifferentiableAt ℂ (rightChartRep e k H) p) :
    HolomorphicGroupLift e x H := by
  let f := rightChartRep e k H
  let j (v : V) := e ((e.symm v * k) * (H x)⁻¹)
  have df : ∀ᶠ p in 𝓝 x, DifferentiableAt ℂ f p := h.mono fun _ hp => hp.2
  have cf : ContinuousAt f x := df.self_of_nhds.continuousAt
  have cs : ContinuousAt e.symm (f x) :=
    e.symm.continuousAt (e.map_source h.self_of_nhds.1)
  have back : (fun p => e.symm (f p) * k) =ᶠ[𝓝 x] H := by
    filter_upwards [h] with p hp
    change e.symm (e (H p * k⁻¹)) * k = H p
    rw [e.left_inv hp.1,inv_mul_cancel_right]
  have ch : ContinuousAt H x := by
    have c : ContinuousAt (fun p => e.symm (f p) * k) x :=
      (cs.comp cf).mul continuousAt_const
    exact c.congr back
  have src : H x * (H x)⁻¹ ∈ e.source := by
    rw [mul_inv_cancel]
    exact atlas.1
  have dj : ∀ᶠ v in 𝓝 (f x), DifferentiableAt ℂ j v :=
    atlas.2 k (H x) (H x) h.self_of_nhds.1 src
  have dc := local_comp_diff df dj
  have agree : ∀ᶠ p in 𝓝 x, DifferentiableAt ℂ (j ∘ f) p ∧
      rightChartRep e (H x) H p = (j ∘ f) p := by
    filter_upwards [dc,back] with p dp hp
    refine ⟨dp,?_⟩
    change e (H p * (H x)⁻¹) = e ((e.symm (f p) * k) * (H x)⁻¹)
    rw [hp]
  obtain ⟨U,subU,oU,hU⟩ := _root_.mem_nhds_iff.mp agree
  have dU : DifferentiableOn ℂ (j ∘ f) U :=
    fun p hp => (subU hp).1.differentiableWithinAt
  have dH : DifferentiableOn ℂ (rightChartRep e (H x) H) U :=
    dU.congr (fun p hp => (subU hp).2)
  have c : ContinuousAt (fun p => H p * (H x)⁻¹) x :=
    ch.mul continuousAt_const
  filter_upwards [oU.mem_nhds hU,c (e.open_source.mem_nhds src)] with p hp hs
  exact ⟨hs,dH.differentiableAt (oU.mem_nhds hp)⟩

theorem HolomorphicGroupLift.near [IsTopologicalGroup G]
    (atlas : RightChartTransitions e) {x : E} {H : E → G}
    (h : HolomorphicGroupLift e x H) :
    ∀ᶠ y in 𝓝 x, HolomorphicGroupLift e y H := by
  obtain ⟨U,subU,oU,hU⟩ := _root_.mem_nhds_iff.mp h
  filter_upwards [oU.mem_nhds hU] with y hy
  exact HolomorphicGroupLift.of_chart atlas (H x)
    (mem_of_superset (oU.mem_nhds hy) subU)

theorem HolomorphicGroupLift.local_precomp {x : E} {y : W}
    {H : E → G} (h : HolomorphicGroupLift e x H)
    (q : W → E) (hy : q y = x)
    (hq : ∀ᶠ u in 𝓝 y, DifferentiableAt ℂ q u) :
    HolomorphicGroupLift e y (H ∘ q) := by
  subst x
  filter_upwards [hq,hq.self_of_nhds.continuousAt.eventually h] with u du hu
  exact ⟨hu.1,hu.2.comp u du⟩

theorem GroupGermEq.pullback {a : E → A} {b : W → B}
    {x : E} {y : W} {F H : E → G} (h : GroupGermEq e a x F H)
    (q : W → E) (hy : q y = x)
    (hq : ∀ᶠ u in 𝓝 y, DifferentiableAt ℂ q u)
    (he : AnalyticIdealEq b y (a ∘ q) (fun _ => 0)) :
    GroupGermEq e b y (F ∘ q) (H ∘ q) := by
  subst x
  exact ⟨h.1,h.2.pullback q rfl hq he⟩

theorem HolomorphicGroupLift.comp_eq [FiniteDimensional ℂ E]
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    {b : W → B} {y : W} {H : E → G} {q q' : W → E}
    (h : HolomorphicGroupLift e (q y) H)
    (eq : AnalyticIdealEq b y q q') (hb : b y = 0)
    (hq : ∀ᶠ u in 𝓝 y, DifferentiableAt ℂ q u)
    (hq' : ∀ᶠ u in 𝓝 y, DifferentiableAt ℂ q' u) :
    GroupGermEq e b y (H ∘ q) (H ∘ q') := by
  have he := eq.eq_at hb
  constructor
  · exact congrArg H he
  · change AnalyticIdealEq b y (rightChartRep e (H (q y)) H ∘ q)
      (rightChartRep e (H (q' y)) H ∘ q')
    rw [← he]
    have dh : ∀ᶠ v in 𝓝 (q' y), DifferentiableAt ℂ (rightChartRep e (H (q y)) H) v := by
      rw [← he]
      exact h.mono fun _ hv => hv.2
    exact eq.postcomp hb hq hq' _ dh

end ChartChange

section BaseChange

variable {T S G V : Type*} [TopologicalSpace T] [TopologicalSpace S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {X : AnalyticPresentation T} {Y : AnalyticPresentation S}
  {e : OpenPartialHomeomorph G V} {D : Set ℂ}

/-- Pull back a holomorphic initial frame in group coordinates.
    On overlaps, first change the target chart and then use the
    compatibility of the two ambient lifts of the base map. -/
def ParameterGauge.pullback (F : ParameterGauge Y e)
    (atlas : RightChartTransitions e) (q : AnalyticBaseMap X Y) :
    ParameterGauge X e where
  rep t := F.rep (q.toFun t) ∘ q.lift t
  hol t := (F.hol (q.toFun t)).local_precomp (q.lift t) (q.center t) (q.hol t)
  glue t := by
    have ct : ContinuousAt (Y.coord (q.toFun t)) (q.toFun t) :=
      (Y.coord_cont (q.toFun t)).continuousAt
        ((Y.open_domain (q.toFun t)).mem_nhds (Y.mem_domain (q.toFun t)))
    have cq : ContinuousAt q.toFun t := q.continuous.continuousAt
    have near := (ct.comp cq).eventually
      (HolomorphicGroupLift.near atlas (F.hol (q.toFun t)))
    obtain ⟨U,subU,oU,hU⟩ := _root_.mem_nhds_iff.mp (q.hol t)
    have cx : ContinuousAt (X.coord t) t :=
      (X.coord_cont t).continuousAt ((X.open_domain t).mem_nhds (X.mem_domain t))
    have nearU : ∀ᶠ u in 𝓝 t, X.coord t u ∈ U :=
      cx (oU.mem_nhds hU)
    filter_upwards [q.glue t,cq.eventually (F.glue (q.toFun t)),
      (X.open_domain t).mem_nhds (X.mem_domain t),
      cq ((Y.open_domain (q.toFun t)).mem_nhds (Y.mem_domain (q.toFun t))),
      near,nearU] with u hu hF hx hy hn huU
    let a := Y.transition (q.toFun t) (q.toFun u) ∘ q.lift u
    let b := q.lift t ∘ X.transition t u
    have da : ∀ᶠ v in 𝓝 (X.center u), DifferentiableAt ℂ a v := by
      apply local_comp_diff (q.hol u)
      rw [q.center u]
      exact Y.transition_hol (q.toFun t) (q.toFun u) hy
    have db : ∀ᶠ v in 𝓝 (X.center u), DifferentiableAt ℂ b v := by
      have dx := X.transition_hol t u hx
      apply local_comp_diff dx
      have hcoord : X.transition t u (X.center u) = X.coord t u :=
        (X.transition_coord t u hx).self_of_nhds
      rw [hcoord]
      exact mem_of_superset (oU.mem_nhds huU) subU
    have ha : a (X.center u) = Y.coord (q.toFun t) (q.toFun u) := by
      change Y.transition (q.toFun t) (q.toFun u) (q.lift u (X.center u)) = _
      rw [q.center u]
      exact (Y.transition_coord (q.toFun t) (q.toFun u) hy).self_of_nhds
    have hh : HolomorphicGroupLift e (a (X.center u)) (F.rep (q.toFun t)) := by
      rw [ha]
      exact hn
    have zero : X.equations u (X.center u) = 0 :=
      (X.coord_mem u u (X.mem_domain u)).2
    have first := GroupGermEq.pullback hF (q.lift u) (q.center u) (q.hol u) (q.ideal u)
    have second := HolomorphicGroupLift.comp_eq hh
      (show AnalyticIdealEq (X.equations u) (X.center u) a b from hu) zero da db
    exact first.trans second

/-- Pullback is well defined on the quotient by the analytic ideals. -/
def gaugeBaseChange (atlas : RightChartTransitions e) (q : AnalyticBaseMap X Y) :
    Quotient (parameterGaugeSetoid Y e) → Quotient (parameterGaugeSetoid X e) :=
  Quotient.map (fun F : ParameterGauge Y e => F.pullback atlas q) (by
    intro F H h t
    exact GroupGermEq.pullback (h (q.toFun t)) (q.lift t) (q.center t)
      (q.hol t) (q.ideal t))

/-- A parallel gauge can be pulled back using its initial slice.
    The next lemma identifies this construction with ordinary composition
    at every joint germ on the disc. -/
def ParallelGauge.pullback (F : ParallelGauge Y e D)
    (atlas : RightChartTransitions e) (q : AnalyticBaseMap X Y) (h0 : 0 ∈ D) :
    ParallelGauge X e D :=
  ((F.initial h0).pullback atlas q).constantExtension D

theorem ParallelGauge.pullback_germ (F : ParallelGauge Y e D)
    (atlas : RightChartTransitions e) (q : AnalyticBaseMap X Y)
    (oD : IsOpen D) (cD : IsPreconnected D) (h0 : 0 ∈ D)
    (t : T) (z : ℂ) (hz : z ∈ D) :
    GroupGermEq e (fun p : ℂ × X.Model t => X.equations t p.2)
      (z,X.center t) ((F.pullback atlas q h0).rep t z)
      (fun p => F.rep (q.toFun t) z (p.1,q.lift t p.2)) := by
  let φ (p : ℂ × X.Model t) := (p.1,q.lift t p.2)
  have center : φ (z,X.center t) = (z,Y.center (q.toFun t)) := by
    change (z,q.lift t (X.center t)) = _
    rw [q.center t]
  have sndc : ContinuousAt (fun p : ℂ × X.Model t => p.2) (z,X.center t) :=
    continuousAt_snd
  have dφ : ∀ᶠ p in 𝓝 (z,X.center t), DifferentiableAt ℂ φ p := by
    filter_upwards [sndc.eventually (q.hol t)] with p hp
    exact differentiableAt_fst.prodMk (hp.comp p differentiableAt_snd)
  have ideal := (q.ideal t).precomp Prod.snd differentiable_snd
    (y := (z,X.center t)) rfl
  exact (F.eq_initial oD cD h0 (q.toFun t) z hz).symm.pullback φ center dφ ideal

def parallelBaseChange (atlas : RightChartTransitions e) (q : AnalyticBaseMap X Y)
    {D : Set ℂ} (h0 : 0 ∈ D) :
    Quotient (parallelGaugeSetoid Y e D) → Quotient (parallelGaugeSetoid X e D) :=
  gaugeExtension X e D ∘ gaugeBaseChange atlas q ∘ gaugeRestriction Y e h0

/-- In the horizontal frame the inverse restriction commutes with
    holomorphic base change. This is equality of analytic gauges,
    and `ParallelGauge.pullback_germ` gives the joint representatives. -/
theorem gaugeExtension_natural (atlas : RightChartTransitions e)
    (q : AnalyticBaseMap X Y) (oD : IsOpen D) (cD : IsPreconnected D)
    (h0 : 0 ∈ D) (F : Quotient (parameterGaugeSetoid Y e)) :
    parallelBaseChange atlas q h0 (gaugeExtension Y e D F) =
      gaugeExtension X e D (gaugeBaseChange atlas q F) := by
  have inv : gaugeRestriction Y e h0 (gaugeExtension Y e D F) = F :=
    (parallelGaugeEquiv Y e oD cD h0).apply_symm_apply F
  change gaugeExtension X e D (gaugeBaseChange atlas q
    (gaugeRestriction Y e h0 (gaugeExtension Y e D F))) = _
  rw [inv]

end BaseChange

end ComplexFiberBundle.Geometry.HodgeVariation

end


noncomputable section

open Set Filter
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation

/- Li–Sheng, Nonlinear harmonic bundles, near line 2841.
   Changing from the original frame to the frame obtained by solving
   the ODE uses multiplication and left division in G. Both operations
   must act on holomorphic germs modulo the full defining ideal. -/
section BinaryGerms

variable {E A V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  {a : E → A} {x : E}

theorem AnalyticIdealEq.pair {f g : E → V} {h k : E → W}
    (hf : AnalyticIdealEq a x f g) (hh : AnalyticIdealEq a x h k) :
    AnalyticIdealEq a x (fun u => (f u,h u)) (fun u => (g u,k u)) := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := hh
  let i := ContinuousLinearMap.inl ℂ V W
  let j := ContinuousLinearMap.inr ℂ V W
  refine ⟨fun u => i.comp (B u) + j.comp (C u), ?_⟩
  filter_upwards [hB,hC] with u hu hv
  refine ⟨((differentiableAt_const i).clm_comp hu.1).add
    ((differentiableAt_const j).clm_comp hv.1), ?_⟩
  change (f u - g u,h u - k u) =
    (B u (a u),(0 : W)) + ((0 : V),C u (a u))
  rw [hu.2,hv.2]
  apply Prod.ext <;> simp

theorem AnalyticIdealEq.congr_germs {f g f' g' : E → V}
    (h : AnalyticIdealEq a x f g) (hf : f' =ᶠ[𝓝 x] f)
    (hg : g' =ᶠ[𝓝 x] g) : AnalyticIdealEq a x f' g' := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,?_⟩
  filter_upwards [hB,hf,hg] with u hu h₁ h₂
  exact ⟨hu.1,by rw [h₁,h₂,hu.2]⟩

variable {G : Type*} [Group G] [TopologicalSpace G]
  {e : OpenPartialHomeomorph G V}

/-- Expression of a binary group operation in charts centered at the
    two arguments and at their image. -/
def binaryInRightCharts (e : OpenPartialHomeomorph G V)
    (op : G → G → G) (k l : G) (p : V × V) : V :=
  e (op (e.symm p.1 * k) (e.symm p.2 * l) * (op k l)⁻¹)

/-- Local coordinate definition of holomorphicity of a binary operation.
    The source condition records the domain of the output chart. -/
def HolomorphicBinary (e : OpenPartialHomeomorph G V)
    (op : G → G → G) : Prop :=
  ∀ k l : G, ∀ᶠ p in 𝓝 (e 1,e 1),
    op (e.symm p.1 * k) (e.symm p.2 * l) * (op k l)⁻¹ ∈ e.source ∧
    DifferentiableAt ℂ (binaryInRightCharts e op k l) p

/-- Complex Lie group data in right translates of a centered identity
    chart. Left division is the holomorphic map (g,h) ↦ g⁻¹h. -/
structure ComplexLieChart (e : OpenPartialHomeomorph G V) : Prop where
  atlas : RightChartTransitions e
  centered : e 1 = 0
  mul : HolomorphicBinary e (fun g h => g * h)
  leftDiv : HolomorphicBinary e (fun g h => g⁻¹ * h)

theorem ComplexLieChart.product_at_identity (L : ComplexLieChart e) :
    ∀ᶠ p in 𝓝 ((0 : V),(0 : V)),
      DifferentiableAt ℂ (groupProductInChart e) p := by
  have h := (L.mul 1 1).mono fun _ hp => hp.2
  have eq : binaryInRightCharts e (fun g h => g * h) 1 1 =
      groupProductInChart e := by
    funext p
    simp only [binaryInRightCharts,groupProductInChart,mul_one,inv_one]
  rw [eq,L.centered] at h
  exact h

variable {op : G → G → G} {f g f' g' : E → G}

private def pairCoordinates (e : OpenPartialHomeomorph G V)
    (x : E) (f g : E → G) (u : E) : V × V :=
  (rightChartRep e (f x) f u,rightChartRep e (g x) g u)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℂ V] in
private theorem pairCoordinates_center (e : OpenPartialHomeomorph G V)
    (x : E) (f g : E → G) :
    pairCoordinates e x f g x = (e 1,e 1) := by
  simp only [pairCoordinates,rightChartRep,mul_inv_cancel]

private theorem pairCoordinates_hol (hf : HolomorphicGroupLift e x f)
    (hg : HolomorphicGroupLift e x g) :
    ∀ᶠ u in 𝓝 x, DifferentiableAt ℂ (pairCoordinates e x f g) u := by
  filter_upwards [hf,hg] with u hu hv
  exact hu.2.prodMk hv.2

private theorem binary_chart_data (hop : HolomorphicBinary e op)
    (hf : HolomorphicGroupLift e x f) (hg : HolomorphicGroupLift e x g) :
    HolomorphicGroupLift e x (fun u => op (f u) (g u)) ∧
    rightChartRep e (op (f x) (g x)) (fun u => op (f u) (g u)) =ᶠ[𝓝 x]
      binaryInRightCharts e op (f x) (g x) ∘ pairCoordinates e x f g := by
  let P := pairCoordinates e x f g
  let K (u : E) := op (f u) (g u)
  let Φ := binaryInRightCharts e op (f x) (g x)
  have dP : ∀ᶠ u in 𝓝 x, DifferentiableAt ℂ P u :=
    pairCoordinates_hol hf hg
  have chart : ∀ᶠ p in 𝓝 (P x),
      op (e.symm p.1 * f x) (e.symm p.2 * g x) * (K x)⁻¹ ∈ e.source ∧
      DifferentiableAt ℂ Φ p := by
    have hcenter : P x = (e 1,e 1) := pairCoordinates_center e x f g
    rw [hcenter]
    exact hop (f x) (g x)
  have agree : ∀ᶠ u in 𝓝 x, K u * (K x)⁻¹ ∈ e.source ∧
      DifferentiableAt ℂ (Φ ∘ P) u ∧
      rightChartRep e (K x) K u = (Φ ∘ P) u := by
    filter_upwards [hf,hg,dP,dP.self_of_nhds.continuousAt.eventually chart]
      with u hu hv dp hc
    have left : e.symm (P u).1 * f x = f u := by
      change e.symm (e (f u * (f x)⁻¹)) * f x = f u
      rw [e.left_inv hu.1,inv_mul_cancel_right]
    have right : e.symm (P u).2 * g x = g u := by
      change e.symm (e (g u * (g x)⁻¹)) * g x = g u
      rw [e.left_inv hv.1,inv_mul_cancel_right]
    have src := hc.1
    rw [left,right] at src
    refine ⟨src,hc.2.comp u dp,?_⟩
    change e (op (f u) (g u) * (K x)⁻¹) =
      e (op (e.symm (P u).1 * f x) (e.symm (P u).2 * g x) * (K x)⁻¹)
    rw [left,right]
  refine ⟨?_,agree.mono fun _ hu => hu.2.2⟩
  obtain ⟨U,subU,oU,hU⟩ := _root_.mem_nhds_iff.mp agree
  have dU : DifferentiableOn ℂ (Φ ∘ P) U :=
    fun u hu => (subU hu).2.1.differentiableWithinAt
  have dK : DifferentiableOn ℂ (rightChartRep e (K x) K) U :=
    dU.congr (fun u hu => (subU hu).2.2)
  filter_upwards [oU.mem_nhds hU] with u hu
  exact ⟨(subU hu).1,dK.differentiableAt (oU.mem_nhds hu)⟩

theorem HolomorphicGroupLift.binary (hop : HolomorphicBinary e op)
    (hf : HolomorphicGroupLift e x f) (hg : HolomorphicGroupLift e x g) :
    HolomorphicGroupLift e x (fun u => op (f u) (g u)) :=
  (binary_chart_data hop hf hg).1

/-- Multiplication and left division respect changes of both local
    representatives, even when the parameter ideal is nonradical. -/
theorem GroupGermEq.binary [FiniteDimensional ℂ E] [FiniteDimensional ℂ A]
    [FiniteDimensional ℂ V] (hop : HolomorphicBinary e op)
    (ha : a x = 0) (ef : GroupGermEq e a x f f') (eg : GroupGermEq e a x g g')
    (hf : HolomorphicGroupLift e x f) (hg : HolomorphicGroupLift e x g)
    (hf' : HolomorphicGroupLift e x f') (hg' : HolomorphicGroupLift e x g') :
    GroupGermEq e a x (fun u => op (f u) (g u)) (fun u => op (f' u) (g' u)) := by
  have pair : AnalyticIdealEq a x (pairCoordinates e x f g)
      (pairCoordinates e x f' g') := ef.2.pair eg.2
  have dΦ : ∀ᶠ v in 𝓝 (pairCoordinates e x f' g' x),
      DifferentiableAt ℂ (binaryInRightCharts e op (f' x) (g' x)) v := by
    rw [pairCoordinates_center]
    exact (hop (f' x) (g' x)).mono fun _ hv => hv.2
  have eq := pair.postcomp ha (pairCoordinates_hol hf hg)
    (pairCoordinates_hol hf' hg') _ dΦ
  have first := (binary_chart_data hop hf hg).2
  have second := (binary_chart_data hop hf' hg').2
  have charts : binaryInRightCharts e op (f x) (g x) =
      binaryInRightCharts e op (f' x) (g' x) := by rw [ef.1,eg.1]
  rw [charts] at first
  refine ⟨?_,eq.congr_germs first second⟩
  change op (f x) (g x) = op (f' x) (g' x)
  rw [ef.1,eg.1]

end BinaryGerms

end ComplexFiberBundle.Geometry.HodgeVariation

end


noncomputable section

open Set Filter
open scoped Topology ContDiff
open NonlinearHodge NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.HodgeVariation

/- Li–Sheng, Nonlinear harmonic bundles, near line 2841.
   In the original frame, horizontality is the right logarithmic
   equation modulo the parameter ideal. For two solutions the common
   infinitesimal left translation cancels in their left quotient.
   Differentiating the quotient in a fixed chart retains the ideal
   coefficients, including for nonreduced parameter spaces. -/
section RelativeEquation

variable {G V E A P : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  {e : OpenPartialHomeomorph G V}

private theorem identity_chart_lift (L : ComplexLieChart e)
    (F : P → V) (dF : Differentiable ℂ F) {x : P} (hx : F x = 0) :
    HolomorphicGroupLift e x (e.symm ∘ F) := by
  have ez : (0 : V) ∈ e.target := by
    rw [← L.centered]
    exact e.map_source L.atlas.1
  have e0 : e.symm 0 = (1 : G) := by
    rw [← L.centered,e.left_inv L.atlas.1]
  have oU : IsOpen (F ⁻¹' e.target) := e.open_target.preimage dF.continuous
  have hU : x ∈ F ⁻¹' e.target := by
    change F x ∈ e.target
    rw [hx]
    exact ez
  have eq : EqOn (rightChartRep e ((e.symm ∘ F) x) (e.symm ∘ F)) F
      (F ⁻¹' e.target) := by
    intro u hu
    change e (e.symm (F u) * (e.symm (F x))⁻¹) = F u
    rw [hx,e0,inv_one,mul_one,e.right_inv hu]
  have d : DifferentiableOn ℂ
      (rightChartRep e ((e.symm ∘ F) x) (e.symm ∘ F)) (F ⁻¹' e.target) :=
    dF.differentiableOn.congr eq
  filter_upwards [oU.mem_nhds hU] with u hu
  refine ⟨?_,d.differentiableAt (oU.mem_nhds hu)⟩
  change e.symm (F u) * (e.symm (F x))⁻¹ ∈ e.source
  rw [hx,e0,inv_one,mul_one]
  exact e.map_target hu

/-- The normalized curve computes the right logarithmic derivative
    in tangent coordinates at the identity. -/
def rightDiscCurve (e : OpenPartialHomeomorph G V)
    (f : ℂ × E → G) (p : ℂ × E) (s : ℂ) : V :=
  e (f (s,p.2) * (f p)⁻¹)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem rightDiscCurve_center (L : ComplexLieChart e)
    (f : ℂ × E → G) (p : ℂ × E) : rightDiscCurve e f p p.1 = 0 := by
  change e (f p * (f p)⁻¹) = 0
  rw [mul_inv_cancel,L.centered]

private theorem rightDiscCurve_recover {f : ℂ × E → G} {p : ℂ × E}
    (h : HolomorphicGroupLift e p f) :
    ∀ᶠ s in 𝓝 p.1, e.symm (rightDiscCurve e f p s) * f p = f (s,p.2) := by
  have c : ContinuousAt (fun s : ℂ => (s,p.2)) p.1 :=
    continuousAt_id.prodMk continuousAt_const
  have near : ∀ᶠ s in 𝓝 p.1, f (s,p.2) * (f p)⁻¹ ∈ e.source :=
    c.eventually (h.mono fun _ hu => hu.1)
  filter_upwards [near] with s hs
  change e.symm (e (f (s,p.2) * (f p)⁻¹)) * f p = f (s,p.2)
  rw [e.left_inv hs,inv_mul_cancel_right]

/-- A function constant on the diagonal kills the diagonal tangent.
    Thus only the difference of the two velocities contributes. -/
private theorem diagonal_curve_derivative
    (K : P × (V × V) → V) {u : P} {z : ℂ} {c d : ℂ → V} {v w k : V}
    (hK : DifferentiableAt ℂ K (u,((0 : V),(0 : V))))
    (diag : ∀ b : V, K (u,(b,b)) = k)
    (hc : c z = 0) (hd : d z = 0)
    (dc : HasDerivAt c v z) (dd : HasDerivAt d w z) :
    HasDerivAt (fun s => K (u,(c s,d s)))
      (fderiv ℂ K (u,((0 : V),(0 : V))) ((0 : P),((0 : V),w-v))) z := by
  have vary (b : ℂ → V) (a : V) (hb : b z = 0) (db : HasDerivAt b a z) :
      HasDerivAt (fun s => K (u,(c s,b s)))
        (fderiv ℂ K (u,((0 : V),(0 : V))) ((0 : P),(v,a))) z := by
    have path : HasDerivAt (fun s => (u,(c s,b s))) ((0 : P),(v,a)) z :=
      (hasDerivAt_const z u).prodMk (dc.prodMk db)
    have dk : DifferentiableAt ℂ K (u,(c z,b z)) := by
      rw [hc,hb]
      exact hK
    simpa only [Function.comp_def,hc,hb] using
      dk.hasFDerivAt.comp_hasDerivAt z path
  have same : (fun s => K (u,(c s,c s))) = (fun _ : ℂ => k) :=
    funext fun s => diag (c s)
  have kill : fderiv ℂ K (u,((0 : V),(0 : V))) ((0 : P),(v,v)) = 0 := by
    have h := vary c v hc dc
    rw [same] at h
    exact h.deriv.symm.trans (hasDerivAt_const z k).deriv
  have split : ((0 : P),((0 : V),w-v)) =
      ((0 : P),(v,w)) - ((0 : P),(v,v)) := by
    change ((0 : P),((0 : V),w-v)) = ((0 : P)-0,(v-v,w-v))
    rw [sub_self,sub_self]
  rw [split,map_sub,kill,sub_zero]
  exact vary d w hd dd

/-- The coefficient of a frame vanishes exactly when its right
    logarithmic derivative equals the negative original coefficient
    in the analytic structure sheaf. The ambient defect is allowed
    to be any holomorphic combination of the parameter equations. -/
def HorizontalInFrame (e : OpenPartialHomeomorph G V) (a : E → A)
    (p : ℂ × E) (α : ℂ × E → V) (f : ℂ × E → G) : Prop :=
  ∃ B : ℂ × E → A →L[ℂ] V, ∀ᶠ u in 𝓝 p,
    DifferentiableAt ℂ B u ∧
    HasDerivAt (rightDiscCurve e f u) (-α u + B u (a u.2)) u.1

variable [IsTopologicalGroup G] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ A]

omit [FiniteDimensional ℂ A] in
/-- Two horizontal frames in the same original trivialization differ
    by a gauge with zero relative derivative. The chart used for this
    derivative is fixed at the value of the quotient at `p`. -/
theorem HorizontalInFrame.relative_zero
    (L : ComplexLieChart e) {a : E → A} {p : ℂ × E}
    {α : ℂ × E → V} {g f : ℂ × E → G}
    (hg : HolomorphicGroupLift e p g) (hf : HolomorphicGroupLift e p f)
    (dg : HorizontalInFrame e a p α g) (df : HorizontalInFrame e a p α f) :
    ZeroDiscDerivative a p
      (rightChartRep e ((g p)⁻¹ * f p) (fun u => (g u)⁻¹ * f u)) := by
  let ι (u : ℂ × E) := (u,((0 : V),(0 : V)))
  let J (q : (ℂ × E) × (V × V)) :=
    (e.symm q.2.1 * g q.1)⁻¹ * (e.symm q.2.2 * f q.1)
  let K := rightChartRep e (J (ι p)) J
  have dι : Differentiable ℂ ι := fun _ =>
    differentiableAt_id.prodMk (differentiableAt_const ((0 : V),(0 : V)))
  have d₁ : Differentiable ℂ (fun q : (ℂ × E) × (V × V) => q.2.1) :=
    differentiable_fst.comp differentiable_snd
  have d₂ : Differentiable ℂ (fun q : (ℂ × E) × (V × V) => q.2.2) :=
    differentiable_snd.comp differentiable_snd
  have h₁ := identity_chart_lift L _ d₁ (x := ι p) rfl
  have h₂ := identity_chart_lift L _ d₂ (x := ι p) rfl
  have hgp := hg.precomp Prod.fst differentiable_fst (y := ι p) rfl
  have hfp := hf.precomp Prod.fst differentiable_fst (y := ι p) rfl
  have hJ : HolomorphicGroupLift e (ι p) J := by
    have lift := HolomorphicGroupLift.binary
      (op := fun a b : G => a⁻¹ * b) L.leftDiv
      (HolomorphicGroupLift.binary L.mul h₁ hgp)
      (HolomorphicGroupLift.binary L.mul h₂ hfp)
    exact lift
  have dK : ∀ᶠ q in 𝓝 (ι p), DifferentiableAt ℂ K q :=
    hJ.mono fun _ hq => hq.2
  obtain ⟨U,subU,oU,hU⟩ := _root_.mem_nhds_iff.mp dK
  have dOn : DifferentiableOn ℂ K U :=
    fun q hq => (subU hq).differentiableWithinAt
  have smooth := MultiComplexRegularity.differentiableOn_contDiffOn_complex oU dOn
  have nearU : ∀ᶠ u in 𝓝 p, ι u ∈ U :=
    (dι p).continuousAt (oU.mem_nhds hU)
  have e0 : e.symm 0 = (1 : G) := by
    rw [← L.centered,e.left_inv L.atlas.1]
  have center : J (ι p) = (g p)⁻¹ * f p := by
    simp only [J,ι,e0,one_mul]
  let R : V →L[ℂ] ((ℂ × E) × (V × V)) :=
    (ContinuousLinearMap.inr ℂ (ℂ × E) (V × V)).comp
      (ContinuousLinearMap.inr ℂ V V)
  obtain ⟨B,hB⟩ := dg
  obtain ⟨C,hC⟩ := df
  refine ⟨fun u => (fderiv ℂ K (ι u)).comp (R.comp (C u - B u)),?_⟩
  filter_upwards [nearU,hB,hC,HolomorphicGroupLift.near L.atlas hg,
    HolomorphicGroupLift.near L.atlas hf] with u hu bu cu gu fu
  have d1 : ContDiffAt ℂ 1 (fderiv ℂ K) (ι u) :=
    (smooth.contDiffAt (oU.mem_nhds hu)).fderiv_right
      (WithTop.coe_le_coe.mpr (le_top : (1 + 1 : ℕ∞) ≤ ⊤))
  have d2 : DifferentiableAt ℂ (fderiv ℂ K) (ι u) :=
    d1.differentiableAt one_ne_zero
  refine ⟨(d2.comp u (dι u)).clm_comp
    ((differentiableAt_const R).clm_comp (cu.1.sub bu.1)),?_⟩
  have diag (b : V) : K (u,(b,b)) =
      e (((g u)⁻¹ * f u) * (J (ι p))⁻¹) := by
    change e (((e.symm b * g u)⁻¹ * (e.symm b * f u)) * (J (ι p))⁻¹) = _
    rw [mul_inv_rev,mul_assoc (g u)⁻¹,inv_mul_cancel_left]
  have dk : DifferentiableAt ℂ K (u,((0 : V),(0 : V))) := subU hu
  have deriv := diagonal_curve_derivative K dk diag
    (rightDiscCurve_center L g u) (rightDiscCurve_center L f u) bu.2 cu.2
  have delta : (-α u + C u (a u.2)) - (-α u + B u (a u.2)) =
      (C u - B u) (a u.2) := by
    rw [add_sub_add_left_eq_sub,sub_apply]
  rw [delta] at deriv
  have agree : (fun s : ℂ => rightChartRep e ((g p)⁻¹ * f p)
      (fun v => (g v)⁻¹ * f v) (s,u.2)) =ᶠ[𝓝 u.1]
      (fun s => K (u,(rightDiscCurve e g u s,rightDiscCurve e f u s))) := by
    filter_upwards [rightDiscCurve_recover gu,rightDiscCurve_recover fu]
      with s gs fs
    change e (((g (s,u.2))⁻¹ * f (s,u.2)) * ((g p)⁻¹ * f p)⁻¹) =
      e (((e.symm (rightDiscCurve e g u s) * g u)⁻¹ *
        (e.symm (rightDiscCurve e f u s) * f u)) * (J (ι p))⁻¹)
    rw [gs,fs,center]
  exact deriv.congr_of_eventuallyEq agree

end RelativeEquation

end ComplexFiberBundle.Geometry.HodgeVariation

end


noncomputable section

open Set Filter
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation

/- Li–Sheng, Nonlinear harmonic bundles, near line 2841.
   Work in the original local principal frame. Horizontal sections
   satisfy its logarithmic equation. A normalized solution identifies
   their restriction map with an equivalence by left division and
   multiplication of actual holomorphic group-valued germs. -/
section FrameRestriction

variable {T G V : Type*} [TopologicalSpace T] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {X : AnalyticPresentation T} {e : OpenPartialHomeomorph G V} {D : Set ℂ}

theorem GroupGermEq.of_eventuallyEq {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    {a : E → A} {x : E} {f g : E → G} (h : f =ᶠ[𝓝 x] g) :
    GroupGermEq e a x f g := by
  have he : f x = g x := h.eq_of_nhds
  refine ⟨he,?_⟩
  rw [he]
  refine (AnalyticIdealEq.refl a x (rightChartRep e (g x) g)).congr_germs
    ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [h] with u hu
  simp only [rightChartRep,hu]

/-- Representatives of a holomorphic frame in a given trivialization
    over the disc times the analytic parameter space. -/
structure DiscFrame (X : AnalyticPresentation T)
    (e : OpenPartialHomeomorph G V) (D : Set ℂ) where
  rep : ∀ t, ℂ → ℂ × X.Model t → G
  hol : ∀ t z, z ∈ D → HolomorphicGroupLift e (z,X.center t) (rep t z)
  glue : ∀ t z, z ∈ D → ∀ᶠ p in 𝓝 (z,t),
    GroupGermEq e (fun q : ℂ × X.Model p.2 => X.equations p.2 q.2)
      (p.1,X.center p.2) (rep p.2 p.1)
      (fun q => rep t z (q.1,X.transition t p.2 q.2))

/-- The coefficient is represented in the ambient parameter charts.
    Horizontality is imposed modulo their defining ideals. -/
structure HorizontalFrame (X : AnalyticPresentation T)
    (e : OpenPartialHomeomorph G V) (D : Set ℂ)
    (α : ∀ t, ℂ × X.Model t → V) extends DiscFrame X e D where
  horizontal : ∀ t z, z ∈ D →
    HorizontalInFrame e (X.equations t) (z,X.center t) (α t) (rep t z)

variable {α : ∀ t, ℂ × X.Model t → V}

def ParameterGauge.onDisc (F : ParameterGauge X e) (D : Set ℂ) :
    DiscFrame X e D where
  rep := (F.constantExtension D).rep
  hol := (F.constantExtension D).hol
  glue := (F.constantExtension D).glue

def HorizontalFrame.initial (F : HorizontalFrame X e D α) (h0 : 0 ∈ D) :
    ParameterGauge X e where
  rep t u := F.rep t 0 (0,u)
  hol t := (F.hol t 0 h0).precomp (fun u => ((0 : ℂ),u))
    (sliceDifferentiable (X.Model t)) rfl
  glue t := by
    have c : Continuous (fun u : T => ((0 : ℂ),u)) :=
      continuous_const.prodMk continuous_id
    filter_upwards [(c.continuousAt (x := t)).eventually (F.glue t 0 h0)] with u hu
    exact GroupGermEq.precomp hu (fun v => ((0 : ℂ),v))
      (sliceDifferentiable (X.Model u)) (y := X.center u) rfl

def horizontalFrameSetoid (X : AnalyticPresentation T)
    (e : OpenPartialHomeomorph G V) (D : Set ℂ)
    (α : ∀ t, ℂ × X.Model t → V) : Setoid (HorizontalFrame X e D α) where
  r f g := ∀ t z, z ∈ D →
    GroupGermEq e (fun p : ℂ × X.Model t => X.equations t p.2)
      (z,X.center t) (f.rep t z) (g.rep t z)
  iseqv := by
    constructor
    · intro f t z hz
      exact GroupGermEq.refl _ _ _ _
    · intro f g h t z hz
      exact GroupGermEq.symm (h t z hz)
    · intro f g k h h' t z hz
      exact GroupGermEq.trans (h t z hz) (h' t z hz)

def horizontalFrameRestriction (X : AnalyticPresentation T)
    (e : OpenPartialHomeomorph G V) {D : Set ℂ}
    (α : ∀ t, ℂ × X.Model t → V) (h0 : 0 ∈ D) :
    Quotient (horizontalFrameSetoid X e D α) → Quotient (parameterGaugeSetoid X e) :=
  Quotient.map (fun F : HorizontalFrame X e D α => F.initial h0) (by
    intro F H h t
    exact GroupGermEq.precomp (h t 0 h0) (fun u => ((0 : ℂ),u))
      (sliceDifferentiable (X.Model t)) (y := X.center t) rfl)

/-- Right multiplication by a parameter-dependent initial frame does
    not alter the right logarithmic derivative in the disc direction. -/
theorem HorizontalInFrame.mul_parameter {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    {a : E → A} {p : ℂ × E} {β : ℂ × E → V} {g : ℂ × E → G}
    (dg : HorizontalInFrame e a p β g) (h : E → G) :
    HorizontalInFrame e a p β (fun u => g u * h u.2) := by
  have eq : rightDiscCurve e (fun u => g u * h u.2) = rightDiscCurve e g := by
    funext u s
    change e ((g (s,u.2) * h u.2) * (g u * h u.2)⁻¹) =
      e (g (s,u.2) * (g u)⁻¹)
    rw [mul_inv_rev,mul_assoc,mul_inv_cancel_left]
  unfold HorizontalInFrame
  rw [eq]
  exact dg

variable [IsTopologicalGroup G] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
private theorem lift_on_overlap (L : ComplexLieChart e)
    {t : T} {z : ℂ} {H : ℂ × X.Model t → G}
    (h : HolomorphicGroupLift e (z,X.center t) H) :
    ∀ᶠ p in 𝓝 (z,t), HolomorphicGroupLift e (p.1,X.center p.2)
      (fun r : ℂ × X.Model p.2 => H (r.1,X.transition t p.2 r.2)) := by
  have ct : ContinuousAt (X.coord t) t :=
    (X.coord_cont t).continuousAt ((X.open_domain t).mem_nhds (X.mem_domain t))
  have cs : ContinuousAt (fun p : ℂ × T => p.2) (z,t) := continuousAt_snd
  have cc : ContinuousAt (fun p : ℂ × T => (p.1,X.coord t p.2)) (z,t) :=
    continuousAt_fst.prodMk (ct.comp cs)
  filter_upwards [cc.eventually (HolomorphicGroupLift.near L.atlas h),
    cs ((X.open_domain t).mem_nhds (X.mem_domain t))] with p hp hu
  let φ (r : ℂ × X.Model p.2) := (r.1,X.transition t p.2 r.2)
  have center : φ (p.1,X.center p.2) = (p.1,X.coord t p.2) := by
    exact Prod.ext rfl (X.transition_coord t p.2 hu).self_of_nhds
  have sndc : ContinuousAt (fun r : ℂ × X.Model p.2 => r.2)
      (p.1,X.center p.2) := continuousAt_snd
  have dφ : ∀ᶠ r in 𝓝 (p.1,X.center p.2), DifferentiableAt ℂ φ r := by
    filter_upwards [sndc.eventually (X.transition_hol t p.2 hu)] with r hr
    exact differentiableAt_fst.prodMk (hr.comp r differentiableAt_snd)
  have hh : HolomorphicGroupLift e (p.1,X.coord t p.2) H := hp
  exact hh.local_precomp φ center dφ

/-- Holomorphic group operations act on local representatives and
    preserve their gluing in the analytic structure sheaf. -/
def DiscFrame.binary (L : ComplexLieChart e) (oD : IsOpen D)
    {op : G → G → G} (hop : HolomorphicBinary e op)
    (F H : DiscFrame X e D) : DiscFrame X e D where
  rep t z p := op (F.rep t z p) (H.rep t z p)
  hol t z hz := HolomorphicGroupLift.binary (op := op) hop
    (F.hol t z hz) (H.hol t z hz)
  glue t z hz := by
    have cf : ContinuousAt (fun p : ℂ × T => p.1) (z,t) := continuousAt_fst
    filter_upwards [F.glue t z hz,H.glue t z hz,
      lift_on_overlap (X := X) L (F.hol t z hz),
      lift_on_overlap (X := X) L (H.hol t z hz),cf (oD.mem_nhds hz)]
      with p hF hH dF dH hp
    have zero : X.equations p.2 (X.center p.2) = 0 :=
      (X.coord_mem p.2 p.2 (X.mem_domain p.2)).2
    exact GroupGermEq.binary (op := op) hop zero hF hH
      (F.hol p.2 p.1 hp) (H.hol p.2 p.1 hp) dF dH

/-- The left quotient of two solutions is a parallel gauge. -/
def HorizontalFrame.relative (L : ComplexLieChart e) (oD : IsOpen D)
    (g f : HorizontalFrame X e D α) : ParallelGauge X e D where
  rep t z p := (g.rep t z p)⁻¹ * f.rep t z p
  hol := (DiscFrame.binary L oD (op := fun a b : G => a⁻¹ * b)
    L.leftDiv g.toDiscFrame f.toDiscFrame).hol
  glue := (DiscFrame.binary L oD (op := fun a b : G => a⁻¹ * b)
    L.leftDiv g.toDiscFrame f.toDiscFrame).glue
  vertical t z hz := HorizontalInFrame.relative_zero L
    (g.hol t z hz) (f.hol t z hz) (g.horizontal t z hz) (f.horizontal t z hz)

/-- Extend an initial frame by multiplying a solution on the right. -/
def HorizontalFrame.twist (L : ComplexLieChart e) (oD : IsOpen D)
    (g : HorizontalFrame X e D α) (F : ParameterGauge X e) :
    HorizontalFrame X e D α where
  toDiscFrame := DiscFrame.binary L oD (op := fun a b : G => a * b)
    L.mul g.toDiscFrame (F.onDisc D)
  horizontal t z hz := (g.horizontal t z hz).mul_parameter (F.rep t)

def HorizontalFrame.Normalized (g : HorizontalFrame X e D α) : Prop :=
  ∀ t, ∀ᶠ u in 𝓝 (X.center t), g.rep t 0 (0,u) = 1

def horizontalFrameExtension (L : ComplexLieChart e) (oD : IsOpen D)
    (g : HorizontalFrame X e D α) :
    Quotient (parameterGaugeSetoid X e) → Quotient (horizontalFrameSetoid X e D α) :=
  Quotient.map (fun F : ParameterGauge X e => HorizontalFrame.twist L oD g F) (by
    intro F H h t z hz
    have zero : X.equations t (X.center t) = 0 :=
      (X.coord_mem t t (X.mem_domain t)).2
    have same := GroupGermEq.refl e (fun p : ℂ × X.Model t => X.equations t p.2)
      (z,X.center t) (g.rep t z)
    have eq := GroupGermEq.precomp (h t) Prod.snd differentiable_snd
      (y := (z,X.center t)) rfl
    exact GroupGermEq.binary (op := fun a b : G => a * b) L.mul zero same eq
      (g.hol t z hz) ((F.onDisc D).hol t z hz)
      (g.hol t z hz) ((H.onDisc D).hol t z hz))

/-- The relative gauge is constant along the connected disc, including
    its nilpotent components. Multiplication recovers the original frame. -/
theorem HorizontalFrame.eq_twist_initial (L : ComplexLieChart e)
    (oD : IsOpen D) (cD : IsPreconnected D) (h0 : 0 ∈ D)
    (g f : HorizontalFrame X e D α) (hg : g.Normalized)
    (t : T) (z : ℂ) (hz : z ∈ D) :
    GroupGermEq e (fun p : ℂ × X.Model t => X.equations t p.2)
      (z,X.center t) (f.rep t z) (fun p => g.rep t z p * f.rep t 0 (0,p.2)) := by
  let R := HorizontalFrame.relative L oD g f
  have sndc : ContinuousAt (fun p : ℂ × X.Model t => p.2) (z,X.center t) :=
    continuousAt_snd
  have start : GroupGermEq e (fun p : ℂ × X.Model t => X.equations t p.2)
      (z,X.center t) (fun p => R.rep t 0 (0,p.2))
      (fun p => f.rep t 0 (0,p.2)) := by
    apply GroupGermEq.of_eventuallyEq
    filter_upwards [sndc.eventually (hg t)] with p hp
    change (g.rep t 0 (0,p.2))⁻¹ * f.rep t 0 (0,p.2) = f.rep t 0 (0,p.2)
    rw [hp,inv_one,one_mul]
  have eq := (R.eq_initial oD cD h0 t z hz).trans start
  have zero : X.equations t (X.center t) = 0 :=
    (X.coord_mem t t (X.mem_domain t)).2
  have same := GroupGermEq.refl e (fun p : ℂ × X.Model t => X.equations t p.2)
    (z,X.center t) (g.rep t z)
  have prod := GroupGermEq.binary
    (a := fun p : ℂ × X.Model t => X.equations t p.2)
    (x := (z,X.center t)) (op := fun a b : G => a * b) L.mul zero same eq
    (g.hol t z hz) (R.hol t z hz) (g.hol t z hz)
    (((f.initial h0).onDisc D).hol t z hz)
  change GroupGermEq e (fun p : ℂ × X.Model t => X.equations t p.2)
    (z,X.center t) (fun p => g.rep t z p * ((g.rep t z p)⁻¹ * f.rep t z p))
    (fun p => g.rep t z p * f.rep t 0 (0,p.2)) at prod
  simpa only [mul_inv_cancel_left] using prod

/-- Restriction of horizontal frames in the original trivialization
    is an equivalence whenever the normalized solution has been constructed. -/
def horizontalFrameRestrictionEquiv (L : ComplexLieChart e)
    (oD : IsOpen D) (cD : IsPreconnected D) (h0 : 0 ∈ D)
    (g : HorizontalFrame X e D α) (hg : g.Normalized) :
    Quotient (horizontalFrameSetoid X e D α) ≃ Quotient (parameterGaugeSetoid X e) where
  toFun := horizontalFrameRestriction X e α h0
  invFun := horizontalFrameExtension L oD g
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro f
    change Quotient.mk (horizontalFrameSetoid X e D α)
      (HorizontalFrame.twist L oD g (f.initial h0)) =
      Quotient.mk (horizontalFrameSetoid X e D α) f
    apply Quotient.sound
    intro t z hz
    exact (HorizontalFrame.eq_twist_initial L oD cD h0 g f hg t z hz).symm
  right_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro F
    change Quotient.mk (parameterGaugeSetoid X e)
      ((HorizontalFrame.twist L oD g F).initial h0) =
      Quotient.mk (parameterGaugeSetoid X e) F
    apply Quotient.sound
    intro t
    apply GroupGermEq.of_eventuallyEq
    filter_upwards [hg t] with u hu
    change g.rep t 0 (0,u) * F.rep t u = F.rep t u
    rw [hu,one_mul]

end FrameRestriction

end ComplexFiberBundle.Geometry.HodgeVariation

end


noncomputable section

open Set Filter
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation

/- Li–Sheng, Nonlinear harmonic bundles, near line 2841.
   Pullback along the identity on the disc and an analytic parameter
   map preserves the horizontal equation. We construct this pullback
   by composition of joint representatives in the original frame. -/

def withDisc {E W : Type*} (q : E → W) (p : ℂ × E) : ℂ × W :=
  (p.1,q p.2)

section LiftDisc

variable {E W A B V G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [Group G] [TopologicalSpace G]
  {e : OpenPartialHomeomorph G V} {q q' : E → W}
  {x : E} {y : W} {a : E → A} {b : W → B}

private theorem withDisc_hol
    (hq : ∀ᶠ u in 𝓝 x, DifferentiableAt ℂ q u) (z : ℂ) :
    ∀ᶠ p in 𝓝 (z,x), DifferentiableAt ℂ (withDisc q) p := by
  have c : ContinuousAt (fun p : ℂ × E => p.2) (z,x) := continuousAt_snd
  filter_upwards [c.eventually hq] with p hp
  exact differentiableAt_fst.prodMk (hp.comp p differentiableAt_snd)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W] in
private theorem withDisc_center (h : q x = y) (z : ℂ) :
    withDisc q (z,x) = (z,y) := Prod.ext rfl h

theorem AnalyticIdealEq.withDisc_eq (h : AnalyticIdealEq a x q q') (z : ℂ) :
    AnalyticIdealEq (fun p : ℂ × E => a p.2) (z,x)
      (withDisc q) (withDisc q') := by
  have fst := AnalyticIdealEq.refl (fun p : ℂ × E => a p.2) (z,x)
    (fun p => p.1)
  exact fst.pair (h.precomp Prod.snd differentiable_snd (y := (z,x)) rfl)

/-- The equation ideal pulls back in the parameter variables alone.
    The disc derivative therefore acquires the composed matrix of
    coefficients of the source equations. -/
theorem HorizontalInFrame.pullback
    {z : ℂ} {α : ℂ × W → V} {f : ℂ × W → G}
    (h : HorizontalInFrame e b (z,y) α f)
    (q : E → W) (hc : q x = y)
    (hq : ∀ᶠ u in 𝓝 x, DifferentiableAt ℂ q u)
    (hi : AnalyticIdealEq a x (b ∘ q) (fun _ => 0)) :
    HorizontalInFrame e a (z,x) (α ∘ withDisc q) (f ∘ withDisc q) := by
  subst y
  obtain ⟨C,hC⟩ := h
  obtain ⟨K,hK⟩ := hi
  have dq := withDisc_hol hq z
  have cs : ContinuousAt (fun p : ℂ × E => p.2) (z,x) := continuousAt_snd
  have near : ∀ᶠ p in 𝓝 (z,x),
      DifferentiableAt ℂ C (withDisc q p) ∧
      HasDerivAt (rightDiscCurve e f (withDisc q p))
        (-α (withDisc q p) + C (withDisc q p) (b (q p.2))) p.1 :=
    dq.self_of_nhds.continuousAt.eventually hC
  refine ⟨fun p => (C (withDisc q p)).comp (K p.2),?_⟩
  filter_upwards [dq,cs.eventually hK,near] with p dp kp cp
  refine ⟨(cp.1.comp p dp).clm_comp (kp.1.comp p differentiableAt_snd),?_⟩
  have eq : b (q p.2) = K p.2 (a p.2) := by
    simpa only [Function.comp_apply,sub_zero] using kp.2
  have deriv := cp.2
  rw [eq] at deriv
  exact deriv

end LiftDisc

section FrameBaseChange

variable {T S G V : Type*} [TopologicalSpace T] [TopologicalSpace S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {X : AnalyticPresentation T} {Y : AnalyticPresentation S}
  {e : OpenPartialHomeomorph G V} {D : Set ℂ}
  {α : ∀ s, ℂ × Y.Model s → V}

/-- Both ways around a parameter chart overlap admit holomorphic
    ambient lifts at the new center. -/
private theorem AnalyticBaseMap.lift_overlap (q : AnalyticBaseMap X Y) (t : T) :
    ∀ᶠ u in 𝓝 t,
      (∀ᶠ v in 𝓝 (X.center u), DifferentiableAt ℂ
        (Y.transition (q.toFun t) (q.toFun u) ∘ q.lift u) v) ∧
      (∀ᶠ v in 𝓝 (X.center u), DifferentiableAt ℂ
        (q.lift t ∘ X.transition t u) v) ∧
      (Y.transition (q.toFun t) (q.toFun u) ∘ q.lift u) (X.center u) =
        Y.coord (q.toFun t) (q.toFun u) := by
  obtain ⟨U,subU,oU,hU⟩ := _root_.mem_nhds_iff.mp (q.hol t)
  have cx : ContinuousAt (X.coord t) t :=
    (X.coord_cont t).continuousAt ((X.open_domain t).mem_nhds (X.mem_domain t))
  have cq : ContinuousAt q.toFun t := q.continuous.continuousAt
  have nearU : ∀ᶠ u in 𝓝 t, X.coord t u ∈ U := cx (oU.mem_nhds hU)
  filter_upwards [(X.open_domain t).mem_nhds (X.mem_domain t),nearU,
    cq ((Y.open_domain (q.toFun t)).mem_nhds (Y.mem_domain (q.toFun t)))]
    with u hx hu hy
  refine ⟨?_,?_,?_⟩
  · apply local_comp_diff (q.hol u)
    rw [q.center u]
    exact Y.transition_hol (q.toFun t) (q.toFun u) hy
  · apply local_comp_diff (X.transition_hol t u hx)
    have hcoord : X.transition t u (X.center u) = X.coord t u :=
      (X.transition_coord t u hx).self_of_nhds
    rw [hcoord]
    exact mem_of_superset (oU.mem_nhds hu) subU
  · change Y.transition (q.toFun t) (q.toFun u) (q.lift u (X.center u)) = _
    rw [q.center u]
    exact (Y.transition_coord (q.toFun t) (q.toFun u) hy).self_of_nhds

/-- Ordinary composition of frame coordinates with the local lifts
    of the base map. The gluing proof compares the two composites
    modulo the defining ideal of the source analytic space. -/
def DiscFrame.pullback (F : DiscFrame Y e D) (L : ComplexLieChart e)
    (q : AnalyticBaseMap X Y) : DiscFrame X e D where
  rep t z := F.rep (q.toFun t) z ∘ withDisc (q.lift t)
  hol t z hz := (F.hol (q.toFun t) z hz).local_precomp (withDisc (q.lift t))
    (withDisc_center (q.center t) z) (withDisc_hol (q.hol t) z)
  glue t z hz := by
    have cs : ContinuousAt (fun p : ℂ × T => p.2) (z,t) := continuousAt_snd
    have cq : ContinuousAt q.toFun t := q.continuous.continuousAt
    have cp : ContinuousAt (withDisc q.toFun) (z,t) :=
      continuousAt_fst.prodMk (cq.comp cs)
    have cy : ContinuousAt (Y.coord (q.toFun t)) (q.toFun t) :=
      (Y.coord_cont (q.toFun t)).continuousAt
        ((Y.open_domain (q.toFun t)).mem_nhds (Y.mem_domain (q.toFun t)))
    have cqt : ContinuousAt (fun p : ℂ × T => q.toFun p.2) (z,t) :=
      cq.comp cs
    have ccoord : ContinuousAt (fun p : ℂ × T =>
        Y.coord (q.toFun t) (q.toFun p.2)) (z,t) := by
      intro U hU
      exact cqt (cy hU)
    have cc : ContinuousAt (fun p : ℂ × T =>
        (p.1,Y.coord (q.toFun t) (q.toFun p.2))) (z,t) :=
      continuousAt_fst.prodMk ccoord
    have near := cc.eventually
      (HolomorphicGroupLift.near L.atlas (F.hol (q.toFun t) z hz))
    filter_upwards [cp.eventually (F.glue (q.toFun t) z hz),
      cs.eventually (q.glue t),cs.eventually (q.lift_overlap t),near]
      with p hF he hd hn
    let a := Y.transition (q.toFun t) (q.toFun p.2) ∘ q.lift p.2
    let b := q.lift t ∘ X.transition t p.2
    let I (r : ℂ × X.Model p.2) := X.equations p.2 r.2
    let x := (p.1,X.center p.2)
    have zero : I x = 0 := (X.coord_mem p.2 p.2 (X.mem_domain p.2)).2
    have da : ∀ᶠ r in 𝓝 x, DifferentiableAt ℂ (withDisc a) r :=
      withDisc_hol hd.1 p.1
    have db : ∀ᶠ r in 𝓝 x, DifferentiableAt ℂ (withDisc b) r :=
      withDisc_hol hd.2.1 p.1
    have eq : AnalyticIdealEq I x (withDisc a) (withDisc b) :=
      AnalyticIdealEq.withDisc_eq he p.1
    have center : withDisc a x = (p.1,Y.coord (q.toFun t) (q.toFun p.2)) :=
      withDisc_center hd.2.2 p.1
    have hh : HolomorphicGroupLift e (withDisc a x) (F.rep (q.toFun t) z) := by
      rw [center]
      exact hn
    have ideal := (q.ideal p.2).precomp Prod.snd differentiable_snd
      (y := (p.1,X.center p.2)) rfl
    have first := GroupGermEq.pullback (b := I) (y := x) hF
      (withDisc (q.lift p.2)) (withDisc_center (q.center p.2) p.1)
      (withDisc_hol (q.hol p.2) p.1) ideal
    have second := HolomorphicGroupLift.comp_eq
      (q := withDisc a) (q' := withDisc b) (b := I) (y := x) hh eq zero da db
    exact first.trans second

/-- The coefficient of the pulled-back relative connection in the
    pulled-back original frame. -/
def pulledCoefficient (q : AnalyticBaseMap X Y)
    (α : ∀ s, ℂ × Y.Model s → V) (t : T) : ℂ × X.Model t → V :=
  α (q.toFun t) ∘ withDisc (q.lift t)

def HorizontalFrame.pullback (F : HorizontalFrame Y e D α)
    (L : ComplexLieChart e) (q : AnalyticBaseMap X Y) :
    HorizontalFrame X e D (pulledCoefficient q α) where
  toDiscFrame := F.toDiscFrame.pullback L q
  horizontal t z hz := (F.horizontal (q.toFun t) z hz).pullback
    (q.lift t) (q.center t) (q.hol t) (q.ideal t)

theorem HorizontalFrame.Normalized.pullback {g : HorizontalFrame Y e D α}
    (hg : g.Normalized) (L : ComplexLieChart e) (q : AnalyticBaseMap X Y) :
    (g.pullback L q).Normalized := by
  intro t
  have h : ∀ᶠ u in 𝓝 (q.lift t (X.center t)),
      g.rep (q.toFun t) 0 (0,u) = 1 := by
    rw [q.center t]
    exact hg (q.toFun t)
  exact (q.hol t).self_of_nhds.continuousAt.eventually h

/-- Base change of horizontal frame classes, using the joint germs
    themselves, independently of the chosen normalized solution. -/
def horizontalFrameBaseChange (L : ComplexLieChart e) (q : AnalyticBaseMap X Y)
    (D : Set ℂ) (α : ∀ s, ℂ × Y.Model s → V) :
    Quotient (horizontalFrameSetoid Y e D α) →
      Quotient (horizontalFrameSetoid X e D (pulledCoefficient q α)) :=
  Quotient.map (fun F : HorizontalFrame Y e D α => F.pullback L q) (by
    intro F H h t z hz
    have ideal := (q.ideal t).precomp Prod.snd differentiable_snd
      (y := (z,X.center t)) rfl
    exact GroupGermEq.pullback (h (q.toFun t) z hz) (withDisc (q.lift t))
      (withDisc_center (q.center t) z) (withDisc_hol (q.hol t) z) ideal)

/-- Inverse restriction commutes with further base change. On each
    representative this is the identity (g h) ∘ (id,q) =
    (g ∘ (id,q)) (h ∘ q), with h independent of the disc variable. -/
theorem horizontalFrameExtension_natural (L : ComplexLieChart e)
    (oD : IsOpen D) (cD : IsPreconnected D) (h0 : 0 ∈ D)
    (g : HorizontalFrame Y e D α) (hg : g.Normalized)
    (q : AnalyticBaseMap X Y) (F : Quotient (parameterGaugeSetoid Y e)) :
    horizontalFrameBaseChange L q D α
      ((horizontalFrameRestrictionEquiv L oD cD h0 g hg).symm F) =
    (horizontalFrameRestrictionEquiv L oD cD h0 (g.pullback L q)
      (hg.pullback L q)).symm (gaugeBaseChange L.atlas q F) := by
  refine Quotient.inductionOn F ?_
  intro f
  apply Quotient.sound
  intro t z hz
  exact GroupGermEq.refl _ _ _ _

end FrameBaseChange

end ComplexFiberBundle.Geometry.HodgeVariation

end



noncomputable section
open Set Filter
open scoped Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation

/-! Proof of the change-of-chart assertions for analytic parameters.
Germs are taken on the (possibly nonreduced) subspace, not on the
underlying set of its complex points. -/
section Stalks
variable {X Y Z A B C : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  {a : X → A} {b : Y → B} {c : Z → C}
  {x : X} {y : Y} {z : Z} {q : X → Y} {r : Y → Z}

/-- Local ambient representative of a morphism of analytic germs. -/
structure MapGerm (a : X → A) (x : X) (b : Y → B) (y : Y) (q : X → Y) : Prop where
  center : q x = y
  hol : ∀ᶠ t in 𝓝 x, DifferentiableAt ℂ q t
  ideal : AnalyticIdealEq a x (b ∘ q) (fun _ => 0)

theorem MapGerm.comp (hr : MapGerm b y c z r) (hq : MapGerm a x b y q) :
    MapGerm a x c z (r ∘ q) := by
  refine ⟨(congrArg r hq.center).trans hr.center,?_,
    hr.ideal.pullback q hq.center hq.hol hq.ideal⟩
  have ht : Tendsto q (𝓝 x) (𝓝 y) := hq.center ▸ hq.hol.self_of_nhds.continuousAt.tendsto
  filter_upwards [hq.hol,ht.eventually hr.hol] with v hv hw
  exact hw.comp v hv

/-- Adding a free disc coordinate leaves all defining equations in the
parameter variables, so the same germ represents the product morphism. -/
theorem MapGerm.disc (h : MapGerm a x b y q) (s : ℂ) :
    MapGerm (fun p : ℂ × X => a p.2) (s,x)
      (fun p : ℂ × Y => b p.2) (s,y) (withDisc q) := by
  refine ⟨Prod.ext rfl h.center,?_,h.ideal.precomp Prod.snd differentiable_snd
    (y := (s,x)) rfl⟩
  have hh : ContinuousAt (fun p : ℂ × X => p.2) (s,x) := continuousAt_snd
  filter_upwards [hh.eventually h.hol] with p hp
  exact differentiableAt_fst.prodMk (hp.comp p differentiableAt_snd)

/-- All representatives holomorphic on some neighborhood of the point. -/
def scalarReps (x : X) : Subring (X → ℂ) where
  carrier := {f | ∀ᶠ t in 𝓝 x, DifferentiableAt ℂ f t}
  one_mem' := Eventually.of_forall fun _ => differentiableAt_const _
  zero_mem' := Eventually.of_forall fun _ => differentiableAt_const _
  neg_mem' := fun hf => (show ∀ᶠ t in 𝓝 x, DifferentiableAt ℂ _ t from hf).mono
    fun _ h => h.neg
  add_mem' := by
    intro f g hf hg
    exact (Eventually.and hf hg).mono fun t ht => ht.1.add ht.2
  mul_mem' := by
    intro f g hf hg
    exact (Eventually.and hf hg).mono fun t ht => ht.1.mul ht.2

/-- The relation includes the germs vanishing on an ambient neighborhood.
The coefficients witnessing ideal membership are holomorphic germs. -/
def zeroGerms (a : X → A) (x : X) : Ideal (scalarReps x) where
  carrier := {f | AnalyticIdealEq a x f.val (fun _ => 0)}
  zero_mem' := AnalyticIdealEq.refl _ _ _
  add_mem' := by
    rintro f g ⟨F,hF⟩ ⟨H,hH⟩
    refine ⟨F + H,?_⟩
    filter_upwards [hF,hH] with t ht ht'
    refine ⟨ht.1.add ht'.1,?_⟩
    change f.val t + g.val t - 0 = (F t + H t) (a t)
    rw [add_apply,← ht.2,← ht'.2,sub_zero,sub_zero,sub_zero]
  smul_mem' := by
    rintro f g ⟨H,hH⟩
    have hf : ∀ᶠ t in 𝓝 x, DifferentiableAt ℂ f.val t := f.property
    refine ⟨f.val • H,?_⟩
    filter_upwards [hf,hH] with t ht ht'
    refine ⟨ht.smul ht'.1,?_⟩
    change f.val t * g.val t - 0 = f.val t * H t (a t)
    rw [← ht'.2,sub_zero,sub_zero]

abbrev analyticStalk (a : X → A) (x : X) := (scalarReps x) ⧸ zeroGerms a x

theorem stalk_eq (a : X → A) (x : X) (f g : scalarReps x) :
    Ideal.Quotient.mk (zeroGerms a x) f = Ideal.Quotient.mk (zeroGerms a x) g ↔
      AnalyticIdealEq a x f.val g.val := by
  rw [Ideal.Quotient.eq]
  change AnalyticIdealEq a x (fun t => f.val t - g.val t) (fun _ => 0) ↔ _
  simp only [AnalyticIdealEq,sub_zero]

/-- Evaluation survives passage to the nonreduced stalk. -/
def residue (a : X → A) (x : X) (hx : a x = 0) : analyticStalk a x →+* ℂ :=
  Ideal.Quotient.lift (zeroGerms a x) ((Pi.evalRingHom _ x).comp (scalarReps x).subtype)
    (fun f hf => AnalyticIdealEq.eq_at
      (show AnalyticIdealEq a x f.val (fun _ => 0) from hf) hx)

def MapGerm.reps (h : MapGerm a x b y q) : scalarReps y →+* scalarReps x where
  toFun f := ⟨f.val ∘ q, by
    have hf : ∀ᶠ v in 𝓝 y, DifferentiableAt ℂ f.val v := f.property
    have ht : Tendsto q (𝓝 x) (𝓝 y) := h.center ▸ h.hol.self_of_nhds.continuousAt.tendsto
    exact (h.hol.and (ht.eventually hf)).mono fun u hu => hu.2.comp u hu.1⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Pullback on the actual rings of analytic germs. -/
def MapGerm.stalk (h : MapGerm a x b y q) : analyticStalk b y →+* analyticStalk a x :=
  Ideal.quotientMap (zeroGerms a x) h.reps (by
    intro f hf
    exact AnalyticIdealEq.pullback (show AnalyticIdealEq b y f.val (fun _ => 0) from hf)
      q h.center h.hol h.ideal)

theorem MapGerm.stalk_mk (h : MapGerm a x b y q) (f : scalarReps y) :
    h.stalk (Ideal.Quotient.mk (zeroGerms b y) f) =
      Ideal.Quotient.mk (zeroGerms a x) (h.reps f) :=
  Ideal.quotientMap_mk

theorem MapGerm.residue_stalk (h : MapGerm a x b y q) (hx : a x = 0) (hy : b y = 0)
    (f : analyticStalk b y) : residue a x hx (h.stalk f) = residue b y hy f := by
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective f
  rw [h.stalk_mk]
  exact congrArg g.val h.center

theorem MapGerm.stalk_comp (hr : MapGerm b y c z r) (hq : MapGerm a x b y q)
    (f : analyticStalk c z) : (hr.comp hq).stalk f = hq.stalk (hr.stalk f) := by
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective f
  rw [MapGerm.stalk_mk,hr.stalk_mk,hq.stalk_mk]
  rfl

theorem MapGerm.stalk_congr [FiniteDimensional ℂ X] [FiniteDimensional ℂ A]
    [FiniteDimensional ℂ Y] (h : MapGerm a x b y q) {q' : X → Y}
    (h' : MapGerm a x b y q') (hx : a x = 0) (he : AnalyticIdealEq a x q q') :
    h.stalk = h'.stalk := by
  apply RingHom.ext
  intro f
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective f
  rw [h.stalk_mk,h'.stalk_mk,stalk_eq]
  refine he.postcomp hx h.hol h'.hol g.val ?_
  rw [h'.center]
  exact g.property

theorem stalk_unit_iff (a : X → A) (x : X) (hx : a x = 0)
    (f : analyticStalk a x) : IsUnit f ↔ residue a x hx f ≠ 0 := by
  refine ⟨fun h => (h.map (residue a x hx)).ne_zero,?_⟩
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective f
  intro h
  have hv : g.val x ≠ 0 := h
  have hg : ∀ᶠ t in 𝓝 x, DifferentiableAt ℂ g.val t := g.property
  have hn : ∀ᶠ t in 𝓝 x, g.val t ≠ 0 :=
    hg.self_of_nhds.continuousAt.eventually (isOpen_ne.mem_nhds hv)
  let k : scalarReps x := ⟨fun t => (g.val t)⁻¹,by
    exact (hg.and hn).mono fun t ht => ht.1.inv ht.2⟩
  apply IsUnit.of_mul_eq_one (Ideal.Quotient.mk (zeroGerms a x) k)
  rw [← map_mul,← map_one (Ideal.Quotient.mk (zeroGerms a x)),stalk_eq]
  refine (AnalyticIdealEq.refl a x (fun _ => (1 : ℂ))).congr_germs ?_
    (Eventually.of_forall fun _ => rfl)
  filter_upwards [hn] with t ht
  exact mul_inv_cancel₀ ht

theorem analyticStalk_local (a : X → A) (x : X) (hx : a x = 0) :
    IsLocalRing (analyticStalk a x) := by
  let _ : Nontrivial (analyticStalk a x) := ⟨⟨0,1,by
    intro he
    have h := congrArg (residue a x hx) he
    rw [map_zero,map_one] at h
    exact zero_ne_one h⟩⟩
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro f
  rw [stalk_unit_iff a x hx,stalk_unit_iff a x hx,map_sub,map_one]
  by_cases h : residue a x hx f = 0
  · exact Or.inr (by rw [h,sub_zero];exact one_ne_zero)
  · exact Or.inl h

theorem MapGerm.stalk_inverse [FiniteDimensional ℂ X] [FiniteDimensional ℂ A]
    {u : Y → X} (h : MapGerm a x b y q) (k : MapGerm b y a x u)
    (hx : a x = 0) (he : AnalyticIdealEq a x (u ∘ q) id) (f : analyticStalk a x) :
    h.stalk (k.stalk f) = f := by
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective f
  rw [k.stalk_mk,h.stalk_mk,stalk_eq]
  exact he.postcomp hx (k.comp h).hol (Eventually.of_forall fun _ => differentiableAt_id)
    g.val g.property

/-- A change of analytic chart gives an isomorphism without any
invertibility condition on the ambient affine spaces. -/
def MapGerm.stalkEquiv [FiniteDimensional ℂ X] [FiniteDimensional ℂ A]
    [FiniteDimensional ℂ Y] [FiniteDimensional ℂ B]
    {u : Y → X} (h : MapGerm a x b y q) (k : MapGerm b y a x u)
    (hx : a x = 0) (hy : b y = 0)
    (he : AnalyticIdealEq a x (u ∘ q) id)
    (he' : AnalyticIdealEq b y (q ∘ u) id) :
    analyticStalk b y ≃+* analyticStalk a x where
  toFun := h.stalk
  invFun := k.stalk
  left_inv := k.stalk_inverse h hy he'
  right_inv := h.stalk_inverse k hx he
  map_add' := map_add h.stalk
  map_mul' := map_mul h.stalk

section
variable {G V : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ Y]
  {e : OpenPartialHomeomorph G V}

/-- On holomorphic group-valued germs pullback along a change of chart
both preserves and reflects equality, even in nilpotent directions. -/
theorem MapGerm.group_iff [FiniteDimensional ℂ B] {u : Y → X}
    (h : MapGerm a x b y q) (k : MapGerm b y a x u)
    (hy : b y = 0) (he : AnalyticIdealEq b y (q ∘ u) id)
    {f g : Y → G} (hf : HolomorphicGroupLift e y f) (hg : HolomorphicGroupLift e y g) :
    GroupGermEq e a x (f ∘ q) (g ∘ q) ↔ GroupGermEq e b y f g := by
  have restore (p : Y → G) (hp : HolomorphicGroupLift e y p) :
      GroupGermEq e b y ((p ∘ q) ∘ u) p := by
    have hp' : HolomorphicGroupLift e ((q ∘ u) y) p := by
      rw [(h.comp k).center]
      exact hp
    exact hp'.comp_eq he hy (h.comp k).hol (Eventually.of_forall fun _ => differentiableAt_id)
  constructor
  · intro huv
    exact (restore f hf).symm.trans ((huv.pullback u k.center k.hol k.ideal).trans
      (restore g hg))
  · exact fun huv => huv.pullback q h.center h.hol h.ideal
end
end Stalks

section Rechart
variable {T S U : Type*} [TopologicalSpace T] [TopologicalSpace S] [TopologicalSpace U]
   {X : AnalyticPresentation T} {Y : AnalyticPresentation S} {Z : AnalyticPresentation U}

namespace AnalyticPresentation
variable (X : AnalyticPresentation T) (t u : T)

theorem toChart (hu : u ∈ X.domain t) :
    MapGerm (X.equations u) (X.center u) (X.equations t) (X.coord t u) (X.transition t u) :=
  ⟨(X.transition_coord t u hu).self_of_nhds,X.transition_hol t u hu,X.transition_ideal t u hu⟩

def inverseAt (hu : u ∈ X.domain t) : X.Model t → X.Model u :=
  (X.inverse_germ t u hu).choose

theorem undo (hu : u ∈ X.domain t) :
    AnalyticIdealEq (X.equations u) (X.center u)
      (X.inverseAt t u hu ∘ X.transition t u) id :=
  (X.inverse_germ t u hu).choose_spec.2.2.1

theorem redo (hu : u ∈ X.domain t) :
    AnalyticIdealEq (X.equations t) (X.coord t u)
      (X.transition t u ∘ X.inverseAt t u hu) id :=
  (X.inverse_germ t u hu).choose_spec.2.2.2

theorem fromChart (hu : u ∈ X.domain t) :
    MapGerm (X.equations t) (X.coord t u) (X.equations u) (X.center u) (X.inverseAt t u hu) := by
  have hh := (X.inverse_germ t u hu).choose_spec
  refine ⟨?_,hh.1,hh.2.1⟩
  rw [← (X.toChart t u hu).center]
  exact (X.undo t u hu).eq_at (X.coord_mem u u (X.mem_domain u)).2

theorem inverse_coord (hu : u ∈ X.domain t) :
    ∀ᶠ v in 𝓝 u, X.inverseAt t u hu (X.coord t v) = X.coord u v := by
  have hc : ContinuousAt (X.coord u) u :=
    (X.coord_cont u).continuousAt ((X.open_domain u).mem_nhds (X.mem_domain u))
  filter_upwards [hc.eventually (X.undo t u hu).near,
      (X.open_domain u).mem_nhds (X.mem_domain u),X.transition_coord t u hu] with v hv hx he
  rw [← he]
  exact hv.eq_at (X.coord_mem u v hx).2

abbrev localRing (t u : T) := analyticStalk (X.equations t) (X.coord t u)

theorem localRing_local (hu : u ∈ X.domain t) : IsLocalRing (X.localRing t u) :=
  analyticStalk_local _ _ (X.coord_mem t u hu).2

def chartStalk (hu : u ∈ X.domain t) : X.localRing t u ≃+* X.localRing u u :=
  (X.toChart t u hu).stalkEquiv (X.fromChart t u hu)
    (X.coord_mem u u (X.mem_domain u)).2 (X.coord_mem t u hu).2
    (X.undo t u hu) (X.redo t u hu)

/-- Arbitrary charts meeting at u are compared through the centered
chart. All three arrows on a triple overlap are at the very same point. -/
def changeStalk (i j u : T) (hi : u ∈ X.domain i) (hj : u ∈ X.domain j) :
    X.localRing i u ≃+* X.localRing j u :=
  (X.chartStalk i u hi).trans (X.chartStalk j u hj).symm

theorem changeStalk_cocycle (i j k u : T) (hi : u ∈ X.domain i)
    (hj : u ∈ X.domain j) (hk : u ∈ X.domain k) (f : X.localRing i u) :
    X.changeStalk j k u hj hk (X.changeStalk i j u hi hj f) =
      X.changeStalk i k u hi hk f := by
  simp only [changeStalk,RingEquiv.trans_apply,RingEquiv.apply_symm_apply]

theorem changeStalk_inverse (i j u : T) (hi : u ∈ X.domain i)
    (hj : u ∈ X.domain j) (f : X.localRing i u) :
    X.changeStalk j i u hj hi (X.changeStalk i j u hi hj f) = f := by
  rw [X.changeStalk_cocycle]
  exact (X.chartStalk i u hi).symm_apply_apply f

/-- The germ originally chosen at u agrees with these comparisons when
its representative is used at a nearby point v. -/
theorem chartStalk_near (hu : u ∈ X.domain t) :
    ∀ᶠ v in 𝓝 u, ∃ (hv : v ∈ X.domain t) (hv' : v ∈ X.domain u)
      (g : MapGerm (X.equations u) (X.coord u v)
        (X.equations t) (X.coord t v) (X.transition t u)),
      ∀ f : X.localRing t v, g.stalk f = X.changeStalk t u v hv hv' f := by
  have hc : ContinuousAt (X.coord u) u :=
    (X.coord_cont u).continuousAt ((X.open_domain u).mem_nhds (X.mem_domain u))
  filter_upwards [(X.open_domain t).mem_nhds hu,
    (X.open_domain u).mem_nhds (X.mem_domain u),X.transition_coord t u hu,
    hc.eventually (X.transition_ideal t u hu).near,
    hc.eventually (eventually_eventually_nhds.mpr (X.transition_hol t u hu)),
    X.transition_cocycle t u hu] with v hv hv' he ha hd hco
  let g : MapGerm (X.equations u) (X.coord u v)
      (X.equations t) (X.coord t v) (X.transition t u) := ⟨he,hd,ha⟩
  refine ⟨hv,hv',g,?_⟩
  intro f
  apply (X.chartStalk u v hv').injective
  rw [changeStalk,RingEquiv.trans_apply,RingEquiv.apply_symm_apply]
  have h := (g.comp (X.toChart u v hv')).stalk_congr
    (X.toChart t v hv) (X.coord_mem v v (X.mem_domain v)).2 hco
  exact ((g.stalk_comp (X.toChart u v hv') f).symm.trans (congrArg (fun F => F f) h))

end AnalyticPresentation

namespace AnalyticBaseMap

theorem germ (q : AnalyticBaseMap X Y) (u : T) :
    MapGerm (X.equations u) (X.center u) (Y.equations (q.toFun u)) (Y.center (q.toFun u))
      (q.lift u) := ⟨q.center u,q.hol u,q.ideal u⟩

/-- The induced local ring map in arbitrary charts at the source and
target is represented by a holomorphic lift satisfying the ideal condition. -/
def inCharts (q : AnalyticBaseMap X Y) (u i : T) (j : S) (hi : u ∈ X.domain i) :
    X.Model i → Y.Model j :=
  Y.transition j (q.toFun u) ∘ q.lift u ∘ X.inverseAt i u hi

theorem inCharts_germ (q : AnalyticBaseMap X Y) (u i : T) (j : S) (hi : u ∈ X.domain i)
    (hj : q.toFun u ∈ Y.domain j) :
    MapGerm (X.equations i) (X.coord i u) (Y.equations j) (Y.coord j (q.toFun u))
      (q.inCharts u i j hi) :=
  (Y.toChart j (q.toFun u) hj).comp ((q.germ u).comp (X.fromChart i u hi))

theorem inCharts_coord (q : AnalyticBaseMap X Y) (u i : T) (j : S) (hi : u ∈ X.domain i)
    (hj : q.toFun u ∈ Y.domain j) :
    ∀ᶠ v in 𝓝 u, q.inCharts u i j hi (X.coord i v) = Y.coord j (q.toFun v) := by
  filter_upwards [X.inverse_coord i u hi,q.coord u,
      (q.continuous.continuousAt (x := u)).eventually
        (Y.transition_coord j (q.toFun u) hj)] with v hp hv hw
  simp only [inCharts,Function.comp_apply,hp,hv,hw]

theorem inCharts_stalk (q : AnalyticBaseMap X Y) (u i : T) (j : S) (hi : u ∈ X.domain i)
    (hj : q.toFun u ∈ Y.domain j) (f : Y.localRing j (q.toFun u)) :
    X.chartStalk i u hi ((q.inCharts_germ u i j hi hj).stalk f) =
      (q.germ u).stalk (Y.chartStalk j (q.toFun u) hj f) := by
  let g := Y.toChart j (q.toFun u) hj
  let k := X.fromChart i u hi
  let h := X.toChart i u hi
  change h.stalk ((g.comp ((q.germ u).comp k)).stalk f) =
    (q.germ u).stalk (g.stalk f)
  rw [g.stalk_comp ((q.germ u).comp k) f, (q.germ u).stalk_comp k (g.stalk f)]
  exact h.stalk_inverse k (X.coord_mem u u (X.mem_domain u)).2 (X.undo i u hi) _

/-- The pointwise pullbacks come from the original single holomorphic
representative near each point. This is the structure sheaf compatibility
of the analytic base map, including its action on nilpotents. -/
theorem stalk_near (q : AnalyticBaseMap X Y) (t : T) :
    ∀ᶠ u in 𝓝 t, ∃ (hx : u ∈ X.domain t) (hy : q.toFun u ∈ Y.domain (q.toFun t))
      (g : MapGerm (X.equations t) (X.coord t u) (Y.equations (q.toFun t))
        (Y.coord (q.toFun t) (q.toFun u)) (q.lift t)),
      ∀ f : Y.localRing (q.toFun t) (q.toFun u),
        X.chartStalk t u hx (g.stalk f) =
          (q.germ u).stalk (Y.chartStalk (q.toFun t) (q.toFun u) hy f) := by
  have cx : ContinuousAt (X.coord t) t :=
    (X.coord_cont t).continuousAt ((X.open_domain t).mem_nhds (X.mem_domain t))
  filter_upwards [(X.open_domain t).mem_nhds (X.mem_domain t),
    q.continuous.continuousAt (x := t)
      ((Y.open_domain (q.toFun t)).mem_nhds (Y.mem_domain (q.toFun t))),
    q.coord t,cx.eventually (q.ideal t).near,
    cx.eventually (eventually_eventually_nhds.mpr (q.hol t)),q.glue t]
    with u hx hy he hI hD hc
  let g : MapGerm (X.equations t) (X.coord t u) (Y.equations (q.toFun t))
      (Y.coord (q.toFun t) (q.toFun u)) (q.lift t) := ⟨he,hD,hI⟩
  refine ⟨hx,hy,g,?_⟩
  intro f
  let k := X.toChart t u hx
  let l := Y.toChart (q.toFun t) (q.toFun u) hy
  have hh := (l.comp (q.germ u)).stalk_congr (g.comp k)
    (X.coord_mem u u (X.mem_domain u)).2 hc
  change k.stalk (g.stalk f) = (q.germ u).stalk (l.stalk f)
  rw [← g.stalk_comp k f,← l.stalk_comp (q.germ u) f,hh]

end AnalyticBaseMap

section RechartFrames
variable {G V : Type*} [Group G] [TopologicalSpace G]
   [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
   {e : OpenPartialHomeomorph G V} {D : Set ℂ}

/-- Rewriting a group germ in a chart and back preserves its actual
class, not just the value on the reduced subspace. -/
theorem MapGerm.undo_group {E A W B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {a : E → A} {b : W → B} {x : E} {y : W} {q : E → W} {r : W → E}
    (h : MapGerm a x b y q) (k : MapGerm b y a x r)
    (hx : a x = 0) (he : AnalyticIdealEq a x (r ∘ q) id)
    {f : E → G} (hf : HolomorphicGroupLift e x f) :
    GroupGermEq e a x ((f ∘ r) ∘ q) f := by
  have hf' : HolomorphicGroupLift e ((r ∘ q) x) f := by
    rw [(k.comp h).center]
    exact hf
  exact hf'.comp_eq he hx (k.comp h).hol (Eventually.of_forall fun _ => differentiableAt_id)

def ParameterGauge.repIn (F : ParameterGauge X e) (i u : T) (hu : u ∈ X.domain i) :
    X.Model i → G :=
  F.rep u ∘ X.inverseAt i u hu

omit [FiniteDimensional ℂ V] in
theorem ParameterGauge.hol_repIn (F : ParameterGauge X e) (i u : T)
    (hu : u ∈ X.domain i) :
    HolomorphicGroupLift e (X.coord i u) (F.repIn i u hu) :=
  (F.hol u).local_precomp _ (X.fromChart i u hu).center (X.fromChart i u hu).hol

theorem ParameterGauge.recover (F : ParameterGauge X e) (i u : T)
    (hu : u ∈ X.domain i) : GroupGermEq e (X.equations u) (X.center u)
      (F.repIn i u hu ∘ X.transition i u) (F.rep u) :=
  (X.toChart i u hu).undo_group (X.fromChart i u hu)
    (X.coord_mem u u (X.mem_domain u)).2 (X.undo i u hu) (F.hol u)

/-- One ambient representative describes all the nearby points when
each pointwise germ is transported into that *same* ambient chart.
In particular no nilpotent germ can be discarded by changing the chart. -/
theorem ParameterGauge.representable [IsTopologicalGroup G] (atlas : RightChartTransitions e)
    (F : ParameterGauge X e) (i : T) : ∀ᶠ u in 𝓝 i, ∃ hu : u ∈ X.domain i,
      GroupGermEq e (X.equations i) (X.coord i u) (F.repIn i u hu) (F.rep i) := by
  have hc : ContinuousAt (X.coord i) i :=
    (X.coord_cont i).continuousAt ((X.open_domain i).mem_nhds (X.mem_domain i))
  filter_upwards [(X.open_domain i).mem_nhds (X.mem_domain i),F.glue i,
    hc.eventually (HolomorphicGroupLift.near atlas (F.hol i))] with u hu hf hd
  refine ⟨hu,?_⟩
  apply ((X.toChart i u hu).group_iff (X.fromChart i u hu) (X.coord_mem i u hu).2
    (X.redo i u hu) (F.hol_repIn i u hu) hd).mp
  exact (F.recover i u hu).trans hf

theorem gauge_quotient_in_charts (F H : ParameterGauge X e) (i : T → T)
    (hi : ∀ t, t ∈ X.domain (i t)) :
    Quotient.mk (parameterGaugeSetoid X e) F = Quotient.mk (parameterGaugeSetoid X e) H ↔
      ∀ t, GroupGermEq e (X.equations (i t)) (X.coord (i t) t)
        (F.repIn (i t) t (hi t)) (H.repIn (i t) t (hi t)) := by
  rw [Quotient.eq]
  change (∀ t, GroupGermEq e (X.equations t) (X.center t) (F.rep t) (H.rep t)) ↔ _
  apply forall_congr'
  intro t
  exact ((X.fromChart (i t) t (hi t)).group_iff (X.toChart (i t) t (hi t))
    (X.coord_mem t t (X.mem_domain t)).2 (X.undo (i t) t (hi t)) (F.hol t) (H.hol t)).symm

/-- Pullback computed in arbitrary charts agrees with intrinsic pullback
of the initial frame. -/
theorem ParameterGauge.pullback_in_charts [IsTopologicalGroup G] (F : ParameterGauge Y e)
    (atlas : RightChartTransitions e) (q : AnalyticBaseMap X Y) (u i : T) (j : S)
    (hi : u ∈ X.domain i) (hj : q.toFun u ∈ Y.domain j) :
    GroupGermEq e (X.equations i) (X.coord i u)
      (F.repIn j (q.toFun u) hj ∘ q.inCharts u i j hi)
      ((F.pullback atlas q).repIn i u hi) := by
  let k := (q.germ u).comp (X.fromChart i u hi)
  exact (F.recover j (q.toFun u) hj).pullback _ k.center k.hol k.ideal

def DiscFrame.repIn (F : DiscFrame X e D) (i u : T) (hu : u ∈ X.domain i) (z : ℂ) :
    ℂ × X.Model i → G :=
  F.rep u z ∘ withDisc (X.inverseAt i u hu)

omit [FiniteDimensional ℂ V] in
theorem DiscFrame.hol_repIn (F : DiscFrame X e D) (i u : T)
    (hu : u ∈ X.domain i) (z : ℂ) (hz : z ∈ D) :
    HolomorphicGroupLift e (z,X.coord i u) (F.repIn i u hu z) :=
  (F.hol u z hz).local_precomp _ ((X.fromChart i u hu).disc z).center
    ((X.fromChart i u hu).disc z).hol

theorem DiscFrame.recover (F : DiscFrame X e D) (i u : T)
    (hu : u ∈ X.domain i) (z : ℂ) (hz : z ∈ D) :
    GroupGermEq e (fun p : ℂ × X.Model u => X.equations u p.2) (z,X.center u)
      (F.repIn i u hu z ∘ withDisc (X.transition i u)) (F.rep u z) :=
  ((X.toChart i u hu).disc z).undo_group ((X.fromChart i u hu).disc z)
    (X.coord_mem u u (X.mem_domain u)).2 ((X.undo i u hu).withDisc_eq z) (F.hol u z hz)

theorem DiscFrame.representable [IsTopologicalGroup G] (atlas : RightChartTransitions e)
    (F : DiscFrame X e D) (oD : IsOpen D) (i : T) (z : ℂ) (hz : z ∈ D) :
    ∀ᶠ p in 𝓝 (z,i), ∃ h : p.2 ∈ X.domain i,
      GroupGermEq e (fun w : ℂ × X.Model i => X.equations i w.2) (p.1,X.coord i p.2)
        (F.repIn i p.2 h p.1) (F.rep i z) := by
  have hc : ContinuousAt (X.coord i) i :=
    (X.coord_cont i).continuousAt ((X.open_domain i).mem_nhds (X.mem_domain i))
  have h : ContinuousAt (fun p : ℂ × T => (p.1,X.coord i p.2)) (z,i) :=
    continuousAt_fst.prodMk (hc.comp continuousAt_snd)
  have hc' : ContinuousAt (fun p : ℂ × T => p.2) (z,i) := continuousAt_snd
  have hz' : ContinuousAt (fun p : ℂ × T => p.1) (z,i) := continuousAt_fst
  filter_upwards [hc' ((X.open_domain i).mem_nhds (X.mem_domain i)),hz' (oD.mem_nhds hz),
    F.glue i z hz,h.eventually (HolomorphicGroupLift.near atlas (F.hol i z hz))]
    with p hu hp hf hd
  refine ⟨hu,?_⟩
  apply (((X.toChart i p.2 hu).disc p.1).group_iff ((X.fromChart i p.2 hu).disc p.1)
    (X.coord_mem i p.2 hu).2 ((X.redo i p.2 hu).withDisc_eq p.1)
    (F.hol_repIn i p.2 hu p.1 hp) hd).mp
  exact (F.recover i p.2 hu p.1 hp).trans hf

theorem frame_quotient_in_charts {α : ∀ t, ℂ × X.Model t → V}
    (F H : HorizontalFrame X e D α) (i : T → T) (hi : ∀ t, t ∈ X.domain (i t)) :
    Quotient.mk (horizontalFrameSetoid X e D α) F =
      Quotient.mk (horizontalFrameSetoid X e D α) H ↔
      ∀ t z, z ∈ D → GroupGermEq e (fun p : ℂ × X.Model (i t) => X.equations (i t) p.2)
        (z,X.coord (i t) t) (F.toDiscFrame.repIn (i t) t (hi t) z)
        (H.toDiscFrame.repIn (i t) t (hi t) z) := by
  rw [Quotient.eq]
  change (∀ t z, z ∈ D → GroupGermEq e (fun p : ℂ × X.Model t => X.equations t p.2)
    (z,X.center t) (F.rep t z) (H.rep t z)) ↔ _
  apply forall_congr'
  intro t
  apply forall_congr'
  intro z
  apply forall_congr'
  intro hz
  exact (((X.fromChart (i t) t (hi t)).disc z).group_iff
    ((X.toChart (i t) t (hi t)).disc z) (X.coord_mem t t (X.mem_domain t)).2
    ((X.undo (i t) t (hi t)).withDisc_eq z) (F.hol t z hz) (H.hol t z hz)).symm

theorem DiscFrame.pullback_in_charts [IsTopologicalGroup G] (F : DiscFrame Y e D)
    (L : ComplexLieChart e) (q : AnalyticBaseMap X Y) (u i : T) (j : S)
    (hi : u ∈ X.domain i) (hj : q.toFun u ∈ Y.domain j) (z : ℂ) (hz : z ∈ D) :
    GroupGermEq e (fun p : ℂ × X.Model i => X.equations i p.2) (z,X.coord i u)
      (F.repIn j (q.toFun u) hj z ∘ withDisc (q.inCharts u i j hi))
      ((F.pullback L q).repIn i u hi z) := by
  let k := ((q.germ u).comp (X.fromChart i u hi)).disc z
  exact (F.recover j (q.toFun u) hj z hz).pullback _ k.center k.hol k.ideal

omit [FiniteDimensional ℂ V] in
theorem HorizontalFrame.horizontal_in_chart {α : ∀ t, ℂ × X.Model t → V}
    (F : HorizontalFrame X e D α) (i u : T) (hu : u ∈ X.domain i)
    (z : ℂ) (hz : z ∈ D) :
    HorizontalInFrame e (X.equations i) (z,X.coord i u)
      (α u ∘ withDisc (X.inverseAt i u hu)) (F.toDiscFrame.repIn i u hu z) :=
  (F.horizontal u z hz).pullback _ (X.fromChart i u hu).center
    (X.fromChart i u hu).hol (X.fromChart i u hu).ideal

/-- The pullback of a parameter gauge also ignores which representative
of the base morphism was used in these charts. -/
theorem ParameterGauge.pullback_by_any_lift [IsTopologicalGroup G] (F : ParameterGauge Y e)
    (atlas : RightChartTransitions e) (q : AnalyticBaseMap X Y) (u i : T) (j : S)
    (hi : u ∈ X.domain i) (hj : q.toFun u ∈ Y.domain j)
    (p : X.Model i → Y.Model j)
    (hp : ∀ᶠ v in 𝓝 (X.coord i u), DifferentiableAt ℂ p v)
    (he : AnalyticIdealEq (X.equations i) (X.coord i u) (q.inCharts u i j hi) p) :
    GroupGermEq e (X.equations i) (X.coord i u)
      (F.repIn j (q.toFun u) hj ∘ p) ((F.pullback atlas q).repIn i u hi) := by
  have h := q.inCharts_germ u i j hi hj
  have hF : HolomorphicGroupLift e (q.inCharts u i j hi (X.coord i u))
      (F.repIn j (q.toFun u) hj) := by
    rw [h.center]
    exact F.hol_repIn _ _ _
  exact (hF.comp_eq he (X.coord_mem i u hi).2 h.hol hp).symm.trans
    (F.pullback_in_charts atlas q u i j hi hj)

/-- The joint holomorphic germs of a pulled-back disc frame have the
same independence. This applies to the underlying disc frame of every
horizontal frame. -/
theorem DiscFrame.pullback_by_any_lift [IsTopologicalGroup G] (F : DiscFrame Y e D)
    (L : ComplexLieChart e) (q : AnalyticBaseMap X Y) (u i : T) (j : S)
    (hi : u ∈ X.domain i) (hj : q.toFun u ∈ Y.domain j)
    (p : X.Model i → Y.Model j)
    (hp : ∀ᶠ v in 𝓝 (X.coord i u), DifferentiableAt ℂ p v)
    (he : AnalyticIdealEq (X.equations i) (X.coord i u) (q.inCharts u i j hi) p)
    (z : ℂ) (hz : z ∈ D) :
    GroupGermEq e (fun w : ℂ × X.Model i => X.equations i w.2) (z,X.coord i u)
      (F.repIn j (q.toFun u) hj z ∘ withDisc p) ((F.pullback L q).repIn i u hi z) := by
  have h := (q.inCharts_germ u i j hi hj).disc z
  have hF : HolomorphicGroupLift e (withDisc (q.inCharts u i j hi) (z,X.coord i u))
      (F.repIn j (q.toFun u) hj z) := by
    rw [h.center]
    exact F.hol_repIn _ _ _ z hz
  have dp : ∀ᶠ v in 𝓝 (z,X.coord i u), DifferentiableAt ℂ (withDisc p) v := by
    have hc : ContinuousAt (fun v : ℂ × X.Model i => v.2) (z,X.coord i u) := continuousAt_snd
    filter_upwards [hc.eventually hp] with v hv
    exact differentiableAt_fst.prodMk (hv.comp v differentiableAt_snd)
  exact (hF.comp_eq (he.withDisc_eq z) (X.coord_mem i u hi).2 h.hol dp).symm.trans
    (F.pullback_in_charts L q u i j hi hj z hz)

end RechartFrames
end Rechart
end ComplexFiberBundle.Geometry.HodgeVariation
end


noncomputable section

open Set Filter Metric
open scoped Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation

/- Li–Sheng, Nonlinear harmonic bundles, near line 2841.
   Restrict an ambient solution to an analytic parameter chart and
   then along an arbitrary analytic map into that chart. In particular,
   gluing uses the ideal-valued cocycle of the parameter presentations. -/
section ChartSolution

variable {T S G V : Type*} [TopologicalSpace T] [TopologicalSpace S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {X : AnalyticPresentation T} {Y : AnalyticPresentation S}
  {e : OpenPartialHomeomorph G V}

/-- Express a coefficient lifted in the chart at `s` in each of the
    parameter charts meeting its domain. -/
def chartCoefficient (Y : AnalyticPresentation S) (s : S)
    (A : ℂ × Y.Model s → V) (u : S) : ℂ × Y.Model u → V :=
  A ∘ withDisc (Y.transition s u)

/-- An ambient solution gives a normalized horizontal frame after
    every base change whose image lies in the chosen chart region. -/
theorem normalizedFrameFromChart (L : ComplexLieChart e)
    {s : S} {D : Set ℂ} {Ω : Set (Y.Model s)}
    (A : ℂ × Y.Model s → V) (g : ℂ × Y.Model s → G)
    (oD : IsOpen D) (oΩ : IsOpen Ω)
    (maps : MapsTo g (D ×ˢ Ω) e.source)
    (hol : DifferentiableOn ℂ (e ∘ g) (D ×ˢ Ω))
    (init : ∀ v ∈ Ω, g (0,v) = 1)
    (sol : ∀ z ∈ D, ∀ v ∈ Ω,
      HasDerivAt (fun w : ℂ => e (g (w,v) * (g (z,v))⁻¹)) (-A (z,v)) z)
    (q : AnalyticBaseMap X Y)
    (hq : ∀ t, q.toFun t ∈ Y.domain s ∧ Y.coord s (q.toFun t) ∈ Ω) :
    ∃ f : HorizontalFrame X e D (pulledCoefficient q (chartCoefficient Y s A)),
      f.Normalized := by
  let φ (t : T) : X.Model t → Y.Model s :=
    Y.transition s (q.toFun t) ∘ q.lift t
  have center (t : T) : φ t (X.center t) = Y.coord s (q.toFun t) := by
    change Y.transition s (q.toFun t) (q.lift t (X.center t)) = _
    rw [q.center t]
    exact (Y.transition_coord s (q.toFun t) (hq t).1).self_of_nhds
  have inside (t : T) : φ t (X.center t) ∈ Ω := by
    rw [center t]
    exact (hq t).2
  have dφ (t : T) : ∀ᶠ v in 𝓝 (X.center t), DifferentiableAt ℂ (φ t) v := by
    apply local_comp_diff (q.hol t)
    rw [q.center t]
    exact Y.transition_hol s (q.toFun t) (hq t).1
  have compat (t : T) : ∀ᶠ u in 𝓝 t,
      AnalyticIdealEq (X.equations u) (X.center u) (φ u)
        (φ t ∘ X.transition t u) ∧
      (∀ᶠ v in 𝓝 (X.center u),
        DifferentiableAt ℂ (φ t ∘ X.transition t u) v) := by
    have cq : ContinuousAt q.toFun t := q.continuous.continuousAt
    have cy : ContinuousAt (Y.coord (q.toFun t)) (q.toFun t) :=
      (Y.coord_cont (q.toFun t)).continuousAt
        ((Y.open_domain (q.toFun t)).mem_nhds (Y.mem_domain (q.toFun t)))
    have cc : ContinuousAt (fun u => Y.coord (q.toFun t) (q.toFun u)) t := by
      intro U hU
      exact cq (cy hU)
    obtain ⟨U,subU,oU,hU⟩ := _root_.mem_nhds_iff.mp
      (Y.transition_hol s (q.toFun t) (hq t).1)
    have nearU : ∀ᶠ u in 𝓝 t, Y.coord (q.toFun t) (q.toFun u) ∈ U :=
      cc (oU.mem_nhds hU)
    filter_upwards [cq.eventually (Y.transition_cocycle s (q.toFun t) (hq t).1),
      q.glue t,q.lift_overlap t,nearU] with u hcy he hd hu
    have zero : X.equations u (X.center u) = 0 :=
      (X.coord_mem u u (X.mem_domain u)).2
    have hb : (q.lift t ∘ X.transition t u) (X.center u) =
        Y.coord (q.toFun t) (q.toFun u) :=
      (AnalyticIdealEq.eq_at he zero).symm.trans hd.2.2
    have douter : ∀ᶠ v in 𝓝 ((q.lift t ∘ X.transition t u) (X.center u)),
        DifferentiableAt ℂ (Y.transition s (q.toFun t)) v := by
      rw [hb]
      exact mem_of_superset (oU.mem_nhds hu) subU
    have first := AnalyticIdealEq.pullback hcy (q.lift u) (q.center u)
      (q.hol u) (q.ideal u)
    have second := AnalyticIdealEq.postcomp he zero hd.1 hd.2.1
      (Y.transition s (q.toFun t)) douter
    have dcomp := local_comp_diff (f := q.lift t ∘ X.transition t u)
      (g := Y.transition s (q.toFun t)) hd.2.1 douter
    exact ⟨first.symm.trans second,dcomp⟩
  have oP : IsOpen (D ×ˢ Ω) := oD.prod oΩ
  have lift (p : ℂ × Y.Model s) (hp : p ∈ D ×ˢ Ω) :
      HolomorphicGroupLift e p g := by
    apply HolomorphicGroupLift.of_chart L.atlas (1 : G)
    have eq : rightChartRep e 1 g = e ∘ g := by
      funext u
      simp only [rightChartRep,Function.comp_apply,inv_one,mul_one]
    rw [eq]
    filter_upwards [oP.mem_nhds hp] with u hu
    rw [inv_one,mul_one]
    exact ⟨maps hu,hol.differentiableAt (oP.mem_nhds hu)⟩
  have into (t : T) (z : ℂ) (hz : z ∈ D) :
      ∀ᶠ p in 𝓝 (z,X.center t), withDisc (φ t) p ∈ D ×ˢ Ω :=
    (withDisc_hol (dφ t) z).self_of_nhds.continuousAt
      (oP.mem_nhds (show withDisc (φ t) (z,X.center t) ∈ D ×ˢ Ω from
        ⟨hz,inside t⟩))
  let F : DiscFrame X e D := {
    rep := fun t _ => g ∘ withDisc (φ t)
    hol := by
      intro t z hz
      have h := lift (withDisc (φ t) (z,X.center t)) ⟨hz,inside t⟩
      exact h.local_precomp (withDisc (φ t)) rfl (withDisc_hol (dφ t) z)
    glue := by
      intro t z hz
      have cs : ContinuousAt (fun p : ℂ × T => p.2) (z,t) := continuousAt_snd
      have cf : ContinuousAt (fun p : ℂ × T => p.1) (z,t) := continuousAt_fst
      filter_upwards [cs.eventually (compat t),cf (oD.mem_nhds hz)] with p hp hd
      let I (r : ℂ × X.Model p.2) := X.equations p.2 r.2
      let x := (p.1,X.center p.2)
      have zero : I x = 0 := (X.coord_mem p.2 p.2 (X.mem_domain p.2)).2
      have hh : HolomorphicGroupLift e (withDisc (φ p.2) x) g :=
        lift _ ⟨hd,inside p.2⟩
      have eq : AnalyticIdealEq I x (withDisc (φ p.2))
          (withDisc (φ t ∘ X.transition t p.2)) :=
        AnalyticIdealEq.withDisc_eq hp.1 p.1
      exact HolomorphicGroupLift.comp_eq (b := I) (y := x)
        (q := withDisc (φ p.2)) (q' := withDisc (φ t ∘ X.transition t p.2))
        hh eq zero (withDisc_hol (dφ p.2) p.1) (withDisc_hol hp.2 p.1)
  }
  let β := pulledCoefficient q (chartCoefficient Y s A)
  have horizontal (t : T) (z : ℂ) (hz : z ∈ D) :
      HorizontalInFrame e (X.equations t) (z,X.center t) (β t) (F.rep t z) := by
    refine ⟨fun _ => 0,?_⟩
    filter_upwards [into t z hz] with p hp
    refine ⟨differentiableAt_const _,?_⟩
    rw [zero_apply,add_zero]
    exact sol p.1 hp.1 (φ t p.2) hp.2
  let f : HorizontalFrame X e D β := ⟨F,horizontal⟩
  refine ⟨f,?_⟩
  intro t
  have near : ∀ᶠ u in 𝓝 (X.center t), φ t u ∈ Ω :=
    (dφ t).self_of_nhds.continuousAt (oΩ.mem_nhds (inside t))
  filter_upwards [near] with u hu
  exact init (φ t u) hu

end ChartSolution

/- A principal right bundle is described by its holomorphic Čech
   transition functions u_j = u_i h_ij. Each original frame is chosen
   on a patch small enough to lift its coefficient to the ambient
   parameter chart. The connection law below is the stated gauge law
   after applying Ad(h), so the derivative is right logarithmic. -/
section PrincipalAtlas

variable {T G V E A : Type*} [TopologicalSpace T]
  [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- Differential of conjugation at the identity in the fixed chart. -/
def chartAdjoint (e : OpenPartialHomeomorph G V) (h : G) : V →L[ℂ] V :=
  fderiv ℂ (fun v : V => e (h * e.symm v * h⁻¹)) 0

/-- The coefficient `β` in the frame obtained by right multiplication
    by `h` satisfies Ad(h)β = α + (∂h)h⁻¹ in the structure sheaf. -/
def HasRelativeCoefficient (e : OpenPartialHomeomorph G V) (a : E → A)
    (p : ℂ × E) (α : ℂ × E → V) (h : ℂ × E → G) (β : ℂ × E → V) : Prop :=
  ∃ B : ℂ × E → A →L[ℂ] V, ∀ᶠ u in 𝓝 p,
    DifferentiableAt ℂ B u ∧
    HasDerivAt (rightDiscCurve e h u)
      (-α u + chartAdjoint e (h u) (β u) + B u (a u.2)) u.1

theorem hasRelativeCoefficient_zero_iff (e : OpenPartialHomeomorph G V)
    (a : E → A) (p : ℂ × E) (α : ℂ × E → V) (h : ℂ × E → G) :
    HasRelativeCoefficient e a p α h (fun _ => 0) ↔
      HorizontalInFrame e a p α h := by
  simp only [HasRelativeCoefficient,HorizontalInFrame,map_zero,add_zero]

/-- Local trivializations, transition germs and relative connection
    forms of a holomorphic principal right G-bundle on Δ × T. The
    patches are indexed by their centers and can be shrunk independently.
    The chart equations are retained in every overlap identity. -/
structure DiscPrincipalConnection (X : AnalyticPresentation T)
    (e : OpenPartialHomeomorph G V) (Δ : Set ℂ) where
  patch : ℂ × T → Set (ℂ × T)
  open_patch : ∀ i, IsOpen (patch i)
  mem_patch : ∀ i : ℂ × T, i.1 ∈ Δ → i ∈ patch i
  in_base : ∀ i p, p ∈ patch i → p.1 ∈ Δ ∧ p.2 ∈ X.domain i.2
  region : ∀ i : ℂ × T, Set (ℂ × X.Model i.2)
  open_region : ∀ i, IsOpen (region i)
  inside : ∀ i p, p ∈ patch i → (p.1,X.coord i.2 p.2) ∈ region i
  coeff : ∀ i : ℂ × T, ℂ × X.Model i.2 → V
  hol_coeff : ∀ i, DifferentiableOn ℂ (coeff i) (region i)
  gauge : ℂ × T → ℂ × T → ∀ p : ℂ × T, ℂ × X.Model p.2 → G
  hol_gauge : ∀ i j p, p ∈ patch i ∩ patch j →
    HolomorphicGroupLift e (p.1,X.center p.2) (gauge i j p)
  glue_gauge : ∀ i j p, p ∈ patch i ∩ patch j → ∀ᶠ u in 𝓝 p,
    GroupGermEq e (fun v : ℂ × X.Model u.2 => X.equations u.2 v.2)
      (u.1,X.center u.2) (gauge i j u)
      (gauge i j p ∘ withDisc (X.transition p.2 u.2))
  unit_gauge : ∀ i p, p ∈ patch i →
    GroupGermEq e (fun v : ℂ × X.Model p.2 => X.equations p.2 v.2)
      (p.1,X.center p.2) (gauge i i p) (fun _ => 1)
  cocycle : ∀ i j k p, p ∈ patch i ∩ patch j ∩ patch k →
    GroupGermEq e (fun v : ℂ × X.Model p.2 => X.equations p.2 v.2)
      (p.1,X.center p.2) (gauge i k p)
      (fun v => gauge i j p v * gauge j k p v)
  connection_law : ∀ i j p, p ∈ patch i ∩ patch j →
    HasRelativeCoefficient e (X.equations p.2) (p.1,X.center p.2)
      (chartCoefficient X i.2 (coeff i) p.2) (gauge i j p)
      (chartCoefficient X j.2 (coeff j) p.2)

end PrincipalAtlas

universe u₁ u₂

section RelativeFrames

variable {T G V : Type*} [TopologicalSpace T]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {X : AnalyticPresentation T} {e : OpenPartialHomeomorph G V}
  {Δ : Set ℂ}

/-- Li–Sheng, §6, near line 2841, local horizontal frame step for
    de Rham trivialization. The chosen patch supplies a principal frame
    on the entire smaller product. Maps into the open neighborhood are
    written as maps into T with image in that neighborhood. In this
    frame, the two quotient spaces are respectively the holomorphic
    horizontal frames and the initial holomorphic frames. The last
    equality identifies the inverse restrictions under further base
    change by composition of the ambient representatives.
    The local rings and their comparison isomorphisms are constructed
    in chartStalk and changeStalk. The recharting theorems for the frame
    quotients and pullback_by_any_lift identify these operations in any
    source and target charts, also for nonreduced parameters. -/
theorem relativeHorizontalFramesOnDisc (L : ComplexLieChart e)
    (P : DiscPrincipalConnection X e Δ) (hΔ : 0 ∈ Δ) (t₀ : T) :
    ∃ r : ℝ, ∃ hr : 0 < r, ball (0 : ℂ) (2*r) ⊆ Δ ∧
      ∃ U : Set T, IsOpen U ∧ t₀ ∈ U ∧
        ball (0 : ℂ) r ×ˢ U ⊆ P.patch (0,t₀) ∧
        ∀ {S : Type u₁} [TopologicalSpace S] (Y : AnalyticPresentation S)
          (q : AnalyticBaseMap Y X), (∀ s, q.toFun s ∈ U) →
          let D := ball (0 : ℂ) r
          let β := pulledCoefficient q (chartCoefficient X t₀ (P.coeff (0,t₀)))
          Function.Bijective (horizontalFrameRestriction Y e (D := D) β
            (mem_ball_self hr)) ∧
          ∃ f : HorizontalFrame Y e D β, ∃ hf : f.Normalized,
            ∀ {R : Type u₂} [TopologicalSpace R] (Z : AnalyticPresentation R)
              (k : AnalyticBaseMap Z Y) (F : Quotient (parameterGaugeSetoid Y e)),
              horizontalFrameBaseChange L k D β
                ((horizontalFrameRestrictionEquiv L isOpen_ball
                  (convex_ball _ _).isPreconnected (mem_ball_self hr) f hf).symm F) =
              (horizontalFrameRestrictionEquiv L isOpen_ball
                (convex_ball _ _).isPreconnected (mem_ball_self hr)
                (f.pullback L k) (hf.pullback L k)).symm
                  (gaugeBaseChange L.atlas k F) := by
  let i : ℂ × T := (0,t₀)
  have hi : i ∈ P.patch i := P.mem_patch i hΔ
  have hcenter : ((0 : ℂ),X.center t₀) ∈ P.region i := P.inside i i hi
  obtain ⟨R,hR,δ,hδ,g,_,maps,hol,init,sol⟩ :=
    exists_right_log_solution_with_parameters e L.atlas.1 L.centered
      L.product_at_identity (P.coeff i) (P.open_region i) (P.hol_coeff i)
      (t₀ := X.center t₀) hcenter
  have hn : P.patch i ∈ 𝓝 ((0 : ℂ),t₀) := (P.open_patch i).mem_nhds hi
  obtain ⟨B,hB,C,hC,hBC⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨ρ,hρ,hρB⟩ := Metric.mem_nhds_iff.mp hB
  let r := min R (ρ / 2)
  have hr : 0 < r := lt_min hR (half_pos hρ)
  have hrρ : r ≤ ρ / 2 := min_le_right _ _
  have twice : 2*r ≤ ρ := by
    rw [mul_comm]
    exact (le_div_iff₀ (zero_lt_two : (0 : ℝ) < 2)).mp hrρ
  have big : ball (0 : ℂ) (2*r) ⊆ B := (ball_subset_ball twice).trans hρB
  have small : ball (0 : ℂ) r ⊆ ball 0 (2*r) := by
    apply ball_subset_ball
    rw [two_mul]
    exact le_add_of_nonneg_right hr.le
  have hsmall : ball (0 : ℂ) r ⊆ ball 0 R := ball_subset_ball (min_le_left _ _)
  have cx : ContinuousAt (X.coord t₀) t₀ :=
    (X.coord_cont t₀).continuousAt ((X.open_domain t₀).mem_nhds (X.mem_domain t₀))
  have near : ∀ᶠ t in 𝓝 t₀, t ∈ C ∧ t ∈ X.domain t₀ ∧
      X.coord t₀ t ∈ ball (X.center t₀) δ := by
    filter_upwards [hC,(X.open_domain t₀).mem_nhds (X.mem_domain t₀),
      cx (isOpen_ball.mem_nhds (mem_ball_self hδ))] with t hc ht hv
    exact ⟨hc,ht,hv⟩
  obtain ⟨U,subU,oU,hU⟩ := _root_.mem_nhds_iff.mp near
  refine ⟨r,hr,?_,U,oU,hU,?_,?_⟩
  · intro z hz
    have hp : (z,t₀) ∈ P.patch i := hBC ⟨big hz,(subU hU).1⟩
    exact (P.in_base i (z,t₀) hp).1
  · intro p hp
    exact hBC ⟨big (small hp.1),(subU hp.2).1⟩
  · intro S instS Y q hq
    let D := ball (0 : ℂ) r
    let Ω := ball (X.center t₀) δ
    have sm : D ×ˢ Ω ⊆ ball (0 : ℂ) R ×ˢ ball (X.center t₀) δ :=
      fun _ hp => ⟨hsmall hp.1,hp.2⟩
    have rangeq : ∀ s, q.toFun s ∈ X.domain t₀ ∧ X.coord t₀ (q.toFun s) ∈ Ω :=
      fun s => (subU (hq s)).2
    obtain ⟨f,hf⟩ := normalizedFrameFromChart (Y := X) (s := t₀)
      (D := D) (Ω := Ω) L (P.coeff i) g isOpen_ball isOpen_ball
      (fun _ hp => maps (sm hp)) (hol.mono sm) init
      (fun z hz v hv => sol z (hsmall hz) v hv) q rangeq
    have cD : IsPreconnected D := (convex_ball _ _).isPreconnected
    have h0 : (0 : ℂ) ∈ D := mem_ball_self hr
    refine ⟨(horizontalFrameRestrictionEquiv L isOpen_ball cD h0 f hf).bijective,
      f,hf,?_⟩
    intro R' instR Z k F
    exact horizontalFrameExtension_natural L isOpen_ball cD h0 f hf k F

end RelativeFrames

end ComplexFiberBundle.Geometry.HodgeVariation

end
