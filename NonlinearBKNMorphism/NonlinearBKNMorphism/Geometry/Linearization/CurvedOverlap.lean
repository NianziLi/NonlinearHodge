import NonlinearBKNMorphism.Geometry.Linearization.SectionChart

/-!
# Non-horizontal sections and changes of adapted coordinates

Differentiate the transition law for the original lifts in a fiber
direction. The second derivative of the transition appears again in the
derivative of a vertical vector field along the section. The discrepancy
is precisely the inhomogeneous part of the fiber Christoffel law.
-/

noncomputable section

open Filter NzLean.DifferentialGeometry.Lemma232
open NzLean.ComplexGeometry.AssociatedBundle
open scoped Topology

namespace NonlinearBKNMorphism.Linearization.Curved

universe u
variable {B V : Type u}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]

/-- First-order chain rule on a projected pair of functions. -/
private theorem d_split {f g : V → V} {z : V}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (p : Bool) :
    DifferentiableAt ℝ (fun y => splitC p (f y) (g y)) z ∧
    ∀ a : V, fderiv ℝ (fun y => splitC p (f y) (g y)) z a =
      splitC p (fderiv ℝ f z a) (fderiv ℝ g z a) := by
  let L : V × V →L[ℝ] V :=
    (if p then (2 : ℂ)⁻¹ •
        (ContinuousLinearMap.fst ℂ V V - Complex.I • ContinuousLinearMap.snd ℂ V V)
      else (2 : ℂ)⁻¹ •
        (ContinuousLinearMap.fst ℂ V V + Complex.I • ContinuousLinearMap.snd ℂ V V)).restrictScalars ℝ
  have e (a b : V) : L (a,b) = splitC p a b := by cases p <;> rfl
  have d := L.hasFDerivAt.comp z (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
  have q : L ∘ (fun t => (f t,g t)) = fun t => splitC p (f t) (g t) :=
    funext fun t => e _ _
  rw [q] at d
  exact ⟨d.differentiableAt, fun a => (DFunLike.congr_fun d.fderiv a).trans (e _ _)⟩

variable {K Γ Δ : B × V → V} {t : B} {z : V}

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
theorem vertical_eq (h : RelativeAt K (t,z)) (a : V) :
    fderiv ℝ K (t,z) (0,a) = verticalD K (t,z) a := by
  have j := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z)
  exact DFunLike.congr_fun ((h.real.hasFDerivAt.comp z j).fderiv.symm.trans
    (h.fiber.hasFDerivAt.restrictScalars ℝ).fderiv) a

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V] [NormedSpace ℂ V] in
private theorem d_slice (hK : ContDiffAt ℝ 2 K (t,z)) (b : B × V) :
    DifferentiableAt ℝ (fun y => fderiv ℝ K (t,y) b) z ∧
    ∀ a, fderiv ℝ (fun y => fderiv ℝ K (t,y) b) z a =
      fderiv ℝ (fderiv ℝ K) (t,z) (0,a) b := by
  have h := (hK.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have j := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z)
  have e := (h.hasFDerivAt.comp z j).clm_apply (hasFDerivAt_const b z)
  refine ⟨e.differentiableAt, fun a => ?_⟩
  refine (DFunLike.congr_fun e.fderiv a).trans ?_
  simp

/- On the vertical slots, the real Hessian commutes with the complex
projection. This follows from the first-order Cauchy–Riemann equation on
the fiber, without assuming holomorphic dependence on the base. -/
omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
private theorem hessian_split (hK : ContDiffAt ℝ 2 K (t,z))
    (hr : ∀ᶠ y in 𝓝 z, RelativeAt K (t,y)) (p : Bool) (a b c : V) :
    let H := fderiv ℝ (fderiv ℝ K) (t,z)
    splitC p (H (0,a) (0,b)) (H (0,a) (0,c)) = H (0,a) (0,splitC p b c) := by
  have e : (fun y => splitC p (fderiv ℝ K (t,y) (0,b)) (fderiv ℝ K (t,y) (0,c))) =ᶠ[𝓝 z]
      fun y => fderiv ℝ K (t,y) (0,splitC p b c) := by
    filter_upwards [hr] with y hy
    rw [vertical_eq hy, vertical_eq hy, vertical_eq hy]
    exact splitC_map (verticalD K (t,y)).toLinearMap p b c
  have d := DFunLike.congr_fun (e.fderiv_eq (𝕜 := ℝ)) a
  rw [(d_split (d_slice hK (0,b)).1 (d_slice hK (0,c)).1 p).2,
    (d_slice hK _).2, (d_slice hK _).2, (d_slice hK _).2] at d
  exact d

/-- Base derivative of a coordinate transition, split according to type. -/
def basePart (K : B × V → V) (p : Bool) (v : B) (t : B) (z : V) :=
  splitC p (fderiv ℝ K (t,z) (v,0)) (fderiv ℝ K (t,z) (Complex.I • v,0))

/-- The derivative in a fiber direction of the inhomogeneous term. -/
def mixedPart (K : B × V → V) (p : Bool) (v : B) (t : B) (z a : V) :=
  let H := fderiv ℝ (fderiv ℝ K) (t,z)
  splitC p (H (0,a) (v,0)) (H (0,a) (Complex.I • v,0))

omit [IsScalarTower ℝ ℂ B] in
private theorem d_basePart (hK : ContDiffAt ℝ 2 K (t,z)) (p : Bool) (v : B) :
    DifferentiableAt ℝ (basePart K p v t) z ∧
    ∀ a, fderiv ℝ (basePart K p v t) z a = mixedPart K p v t z a := by
  have e := d_split (d_slice hK (v,0)).1 (d_slice hK (Complex.I • v,0)).1 p
  refine ⟨e.1, fun a => ?_⟩
  unfold basePart mixedPart
  rw [e.2, (d_slice hK _).2, (d_slice hK _).2]

variable {x : B} {p : Bool} {v : B}

/-- The ordinary nonlinear lift law, tested near a single point of a
single fiber. The base directions in the two charts may differ. -/
def Related (K Γ Δ : B × V → V) (p : Bool) (v t x : B) (z : V) : Prop :=
  ∀ᶠ y in 𝓝 z, Δ (x,K (t,y)) = basePart K p v t y + verticalD K (t,y) (Γ (t,y))

omit [IsScalarTower ℝ ℂ B] in
theorem vertical_change (hK : ContDiffAt ℝ 2 K (t,z))
    (hr : ∀ᶠ y in 𝓝 z, RelativeAt K (t,y))
    (hΓ : RelativeAt Γ (t,z)) (hΔ : RelativeAt Δ (x,K (t,z)))
    (h : Related K Γ Δ p v t x z) (a : V) :
    verticalD Δ (x,K (t,z)) (verticalD K (t,z) a) =
      mixedPart K p v t z a + (verticalD K (t,z) (verticalD Γ (t,z) a) +
        fderiv ℝ (fderiv ℝ K) (t,z) (0,a) (0,Γ (t,z))) := by
  have e : (fun y => Δ (x,K (t,y))) =ᶠ[𝓝 z]
      fun y => basePart K p v t y + fderiv ℝ K (t,y) (0,Γ (t,y)) := by
    filter_upwards [h, hr] with y hy hy'
    exact hy.trans (by rw [vertical_eq hy'])
  have d₁ := (hΔ.fiber.hasFDerivAt.comp z hr.self_of_nhds.fiber.hasFDerivAt).restrictScalars ℝ
  have d := (hK.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have j := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z)
  have k := (hasFDerivAt_const (𝕜 := ℝ) (0 : B) z).prodMk
    (hΓ.fiber.hasFDerivAt.restrictScalars ℝ)
  have d₂ := (d_basePart hK p v).1.hasFDerivAt.fun_add ((d.hasFDerivAt.comp z j).clm_apply k)
  have de := DFunLike.congr_fun (d₁.fderiv.symm.trans (e.fderiv_eq.trans d₂.fderiv)) a
  change verticalD Δ (x,K (t,z)) (verticalD K (t,z) a) =
    fderiv ℝ (basePart K p v t) z a + (fderiv ℝ K (t,z) (0,verticalD Γ (t,z) a) +
      fderiv ℝ (fderiv ℝ K) (t,z) (0,a) (0,Γ (t,z))) at de
  rwa [(d_basePart hK p v).2, vertical_eq hr.self_of_nhds] at de

variable {u σ σ' : B → V} {τ : B → B}

omit [IsScalarTower ℝ ℂ B] in
private theorem d_frame (hK : ContDiffAt ℝ 2 K (t,u t))
    (hr : ∀ᶠ y in 𝓝 (u t), RelativeAt K (t,y))
    (hu : DifferentiableAt ℝ u t) (hs : DifferentiableAt ℝ σ t) (p : Bool) (v : B) :
    delta p (fun y => fderiv ℝ K (y,u y) (0,σ y)) t v =
      verticalD K (t,u t) (delta p σ t v) + (mixedPart K p v t (u t) (σ t) +
        fderiv ℝ (fderiv ℝ K) (t,u t) (0,σ t) (0,delta p u t v)) := by
  have d := (hK.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have j := (hasFDerivAt_id t).prodMk hu.hasFDerivAt
  have k := (hasFDerivAt_const (𝕜 := ℝ) (0 : B) t).prodMk hs.hasFDerivAt
  have e := (d.hasFDerivAt.comp t j).clm_apply k
  have de (b : B) : fderiv ℝ (fun y => fderiv ℝ K (y,u y) (0,σ y)) t b =
      verticalD K (t,u t) (fderiv ℝ σ t b) +
        (fderiv ℝ (fderiv ℝ K) (t,u t) (0,σ t) (b,0) +
          fderiv ℝ (fderiv ℝ K) (t,u t) (0,σ t) (0,fderiv ℝ u t b)) := by
    refine (DFunLike.congr_fun e.fderiv b).trans ?_
    change fderiv ℝ K (t,u t) (0,fderiv ℝ σ t b) +
      fderiv ℝ (fderiv ℝ K) (t,u t) (b,fderiv ℝ u t b) (0,σ t) = _
    rw [vertical_eq hr.self_of_nhds, (hK.isSymmSndFDerivAt (by simp)).eq, ← map_add]
    simp
  unfold delta
  rw [de, de, splitC_add, splitC_add, hessian_split hK hr]
  exact congrArg (· + _) (splitC_map (verticalD K (t,u t)).toLinearMap p _ _)

omit [IsScalarTower ℝ ℂ V] in
theorem delta_comp {f : B → V} (hf : DifferentiableAt ℝ f (τ t))
    (hτ : DifferentiableAt ℂ τ t) (p : Bool) (v : B) :
    delta p (f ∘ τ) t v = delta p f (τ t) (fderiv ℂ τ t v) := by
  rw [delta, (hf.hasFDerivAt.comp t (hτ.hasFDerivAt.restrictScalars ℝ)).fderiv]
  change splitC p (fderiv ℝ f (τ t) (fderiv ℂ τ t v))
    (fderiv ℝ f (τ t) (fderiv ℂ τ t (Complex.I • v))) = _
  rw [map_smul]
  rfl

omit [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V] in
theorem delta_congr {f g : B → V} (e : f =ᶠ[𝓝 t] g) (p : Bool) (v : B) :
    delta p f t v = delta p g t v := by
  unfold delta
  rw [e.fderiv_eq]

variable {u' : B → V}

theorem defect_change (hK : RelativeAt K (t,u t))
    (hu : DifferentiableAt ℝ u t) (hu' : DifferentiableAt ℝ u' (τ t))
    (hτ : DifferentiableAt ℂ τ t) (he : u' ∘ τ =ᶠ[𝓝 t] fun s => K (s,u s))
    (h : Related K Γ Δ p v t (τ t) (u t)) :
    defect p Δ u' (fderiv ℂ τ t v) (τ t) = verticalD K (t,u t) (defect p Γ u v t) := by
  have d := hK.real.hasFDerivAt.comp t
    ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (u t) t))
  have e : delta p (fun s => K (s,u t)) t v = basePart K p v t (u t) := by
    have e' (b : B) : fderiv ℝ (fun s => K (s,u t)) t b = fderiv ℝ K (t,u t) (b,0) :=
      DFunLike.congr_fun d.fderiv b
    rw [delta, e', e']
    rfl
  have hv : u' (τ t) = K (t,u t) := he.eq_of_nhds
  have h₀ := Filter.Eventually.self_of_nhds h
  rw [defect, ← delta_comp hu' hτ, delta_congr he,
    delta_graph hK.real hK.fiber hu, e, hv, h₀, add_sub_add_left_eq_sub, defect, map_sub]

/-- Transition law of the fiber connection alone. -/
def Christoffel (K : B × V → V) (C C' : B × V → V →L[ℂ] V →L[ℂ] V)
    (t x : B) (z : V) : Prop :=
  ∀ a b, fderiv ℝ (fderiv ℝ K) (t,z) (0,b) (0,a) +
      C' (x,K (t,z)) (verticalD K (t,z) a) (verticalD K (t,z) b) =
    verticalD K (t,z) (C (t,z) a b)

private theorem change_aux {r : V} {C C' : B × V → V →L[ℂ] V →L[ℂ] V}
    (hK : ContDiffAt ℝ 2 K (t,u t))
    (hr : ∀ᶠ y in 𝓝 (u t), RelativeAt K (t,y))
    (hu : DifferentiableAt ℝ u t) (hu' : DifferentiableAt ℝ u' (τ t))
    (hτ : DifferentiableAt ℂ τ t) (he : u' ∘ τ =ᶠ[𝓝 t] fun s => K (s,u s))
    (hΓ : RelativeAt Γ (t,u t)) (hΔ : RelativeAt Δ (τ t,u' (τ t)))
    (h : Related K Γ Δ p v t (τ t) (u t))
    (hc : Christoffel K C C' t (τ t) (u t))
    (hs : DifferentiableAt ℝ σ t)
    (es : σ' (τ t) = verticalD K (t,u t) (σ t))
    (ds : delta p σ' (τ t) (fderiv ℂ τ t v) =
      delta p (fun y => fderiv ℝ K (y,u y) (0,σ y)) t v - r) :
    pullbackD p C' Δ u' (fderiv ℂ τ t v) σ' (τ t) =
      verticalD K (t,u t) (pullbackD p C Γ u v σ t) - r := by
  have hv : u' (τ t) = K (t,u t) := he.eq_of_nhds
  rw [hv] at hΔ
  rw [pullbackD, ds, d_frame hK hr hu hs,
    defect_change hr.self_of_nhds hu hu' hτ he h, hv, es,
    vertical_change hK hr hΓ hΔ h, pullbackD, map_add, map_sub,
    ← hc (defect p Γ u v t) (σ t)]
  have d : ((0 : B), defect p Γ u v t) = (0,delta p u t v) - (0,Γ (t,u t)) := by
    simp [defect]
  rw [d, map_sub]
  abel

/-- Naturality of the full pullback connection, with arbitrary section and
vector field. No flatness, torsion or holomorphic-section condition occurs. -/
theorem pullback_change {C C' : B × V → V →L[ℂ] V →L[ℂ] V}
    (hK : ContDiffAt ℝ 2 K (t,u t))
    (hr : ∀ᶠ y in 𝓝 (u t), RelativeAt K (t,y))
    (hu : DifferentiableAt ℝ u t) (hu' : DifferentiableAt ℝ u' (τ t))
    (hτ : DifferentiableAt ℂ τ t) (he : u' ∘ τ =ᶠ[𝓝 t] fun s => K (s,u s))
    (hΓ : RelativeAt Γ (t,u t)) (hΔ : RelativeAt Δ (τ t,u' (τ t)))
    (h : Related K Γ Δ p v t (τ t) (u t))
    (hc : Christoffel K C C' t (τ t) (u t))
    (hs : DifferentiableAt ℝ σ t) (hs' : DifferentiableAt ℝ σ' (τ t))
    (hsσ : σ' ∘ τ =ᶠ[𝓝 t] fun y => fderiv ℝ K (y,u y) (0,σ y)) :
    pullbackD p C' Δ u' (fderiv ℂ τ t v) σ' (τ t) =
      verticalD K (t,u t) (pullbackD p C Γ u v σ t) := by
  rw [change_aux (r := 0) hK hr hu hu' hτ he hΓ hΔ h hc hs
    (hsσ.eq_of_nhds.trans (vertical_eq hr.self_of_nhds _)) (by
      rw [sub_zero, ← delta_comp hs' hτ, delta_congr hsσ]), sub_zero]

/- A direction held constant on one base chart need not be constant in the
other. The change differentiates to a symmetric Hessian in the pure types
and contributes zero in the mixed types. -/
omit [IsScalarTower ℝ ℂ V] in
private theorem varying_direction {R : B → B →L[ℝ] V}
    (hR : DifferentiableAt ℝ R (τ t)) (hτ : ContDiffAt ℂ 2 τ t)
    (p q : Bool) (v w : B)
    (hI : ∀ b, R (τ t) (Complex.I • b) =
      if q then Complex.I • R (τ t) b else -(Complex.I • R (τ t) b)) :
    delta p (fun s => R (τ s) (fderiv ℂ τ s w)) t v =
      delta p (fun s => R s (fderiv ℂ τ t w)) (τ t) (fderiv ℂ τ t v) +
        (if p = q then R (τ t) (fderiv ℂ (fderiv ℂ τ) t v w) else 0) := by
  have d₀ := hτ.differentiableAt two_ne_zero
  have d := (hR.hasFDerivAt.comp t (d₀.hasFDerivAt.restrictScalars ℝ))
  have e := (hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dw := (e.hasFDerivAt.clm_apply (hasFDerivAt_const w t)).restrictScalars ℝ
  have h₁ := d.clm_apply dw
  have h₂ := d.clm_apply (hasFDerivAt_const (fderiv ℂ τ t w) t)
  have step (a : B) :
      fderiv ℝ (fun s => R (τ s) (fderiv ℂ τ s w)) t a =
        R (τ t) (fderiv ℂ (fderiv ℂ τ) t a w) +
        fderiv ℝ ((fun s => R s (fderiv ℂ τ t w)) ∘ τ) t a := by
    refine (DFunLike.congr_fun h₁.fderiv a).trans ?_
    rw [show fderiv ℝ ((fun s => R s (fderiv ℂ τ t w)) ∘ τ) t = _ from h₂.fderiv]
    change R (τ t) (fderiv ℂ τ t 0 + fderiv ℂ (fderiv ℂ τ) t a w) + _ =
      _ + (R (τ t) 0 + _)
    simp
  have h₃ : DifferentiableAt ℝ (fun s => R s (fderiv ℂ τ t w)) (τ t) :=
    hR.clm_apply (differentiableAt_const _)
  rw [← delta_comp h₃ d₀, delta, step, step, splitC_add, add_comm]
  congr 1
  rw [map_smul, smul_apply, hI]
  cases p <;> cases q <;> simp [splitC, coeff10, coeff01, smul_neg, smul_smul, sub_neg_eq_add,
    ← two_smul ℂ]

/-- One ordered term in the covariant exterior derivative. -/
theorem pullback_change_slot {C C' : B × V → V →L[ℂ] V →L[ℂ] V}
    (hK : ContDiffAt ℝ 2 K (t,u t))
    (hr : ∀ᶠ y in 𝓝 (u t), RelativeAt K (t,y))
    (hu : DifferentiableAt ℝ u t) (hu' : DifferentiableAt ℝ u' (τ t))
    (hτ : ContDiffAt ℂ 2 τ t) (he : u' ∘ τ =ᶠ[𝓝 t] fun s => K (s,u s))
    (hΓ : RelativeAt Γ (t,u t)) (hΔ : RelativeAt Δ (τ t,u' (τ t)))
    (h : Related K Γ Δ p v t (τ t) (u t))
    (hc : Christoffel K C C' t (τ t) (u t))
    (hs : DifferentiableAt ℝ σ t) {R : B → B →L[ℝ] V}
    (hR : DifferentiableAt ℝ R (τ t)) (q : Bool) (w : B)
    (hI : ∀ b, R (τ t) (Complex.I • b) =
      if q then Complex.I • R (τ t) b else -(Complex.I • R (τ t) b))
    (hsσ : (fun y => R (τ y) (fderiv ℂ τ y w)) =ᶠ[𝓝 t]
      fun y => fderiv ℝ K (y,u y) (0,σ y)) :
    pullbackD p C' Δ u' (fderiv ℂ τ t v) (fun s => R s (fderiv ℂ τ t w)) (τ t) =
      verticalD K (t,u t) (pullbackD p C Γ u v σ t) -
        (if p = q then R (τ t) (fderiv ℂ (fderiv ℂ τ) t v w) else 0) := by
  apply change_aux hK hr hu hu' (hτ.differentiableAt two_ne_zero) he hΓ hΔ h hc hs
  · exact hsσ.eq_of_nhds.trans (vertical_eq hr.self_of_nhds _)
  rw [← delta_congr hsσ, varying_direction hR hτ p q v w hI, add_sub_cancel_right]

omit [IsScalarTower ℝ ℂ B] in
theorem smooth_defect (hu : ContDiffAt ℝ 2 u t)
    (hΓ : DifferentiableAt ℝ Γ (t,u t)) (p : Bool) (v : B) :
    DifferentiableAt ℝ (defect p Γ u v) t := by
  have d := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e (a : B) := d.clm_apply (differentiableAt_const a)
  have g := hΓ.comp t (differentiableAt_id.prodMk (hu.differentiableAt two_ne_zero))
  unfold defect
  refine DifferentiableAt.sub ?_ g
  unfold delta
  cases p
  · exact ((e v).add ((e (Complex.I • v)).const_smul Complex.I)).const_smul ((2 : ℂ)⁻¹)
  · exact ((e v).sub ((e (Complex.I • v)).const_smul Complex.I)).const_smul ((2 : ℂ)⁻¹)

end NonlinearBKNMorphism.Linearization.Curved
