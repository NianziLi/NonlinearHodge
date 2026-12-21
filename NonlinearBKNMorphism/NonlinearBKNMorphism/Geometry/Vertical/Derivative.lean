import NonlinearBKNMorphism.Geometry.Linearization.Curvature

/-!
# Restriction of a connection to the graph in a smooth chart

Here the derivative and the pullback are the actual Fréchet derivative
and composition. This gives the local form of Definition 2.19 used in
the second derivative computation, and verifies the metric identity
and the (0,1)-part in these coordinates.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vertical.Derivative

open Filter NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open NonlinearBKNMorphism.Linearization
open scoped Topology

universe u
variable {B V : Type u}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    {u : B → V} {x : B}

/-- Derivatives of a coefficient in two real directions representing
a complexified vector. -/
def along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (p : Bool) (W : B × V → E) (u : B → V) (v x : B) : E :=
  splitC p (fderiv ℝ W (x,u x) (v,fderiv ℝ u x v))
    (fderiv ℝ W (x,u x) (Complex.I • v,fderiv ℝ u x (Complex.I • v)))

omit [NormedSpace ℂ V] in
theorem along_eq_delta {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    {W : B × V → E} {w : B → E} (hu : DifferentiableAt ℝ u x)
    (hW : DifferentiableAt ℝ W (x,u x)) (hw : (fun s => W (s,u s)) =ᶠ[𝓝 x] w)
    (p : Bool) (v : B) : along p W u v x = delta p w x v := by
  have h := hW.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hu.hasFDerivAt)
  have e : fderiv ℝ w x = _ := hw.fderiv_eq.symm.trans h.fderiv
  unfold delta
  rw [e]
  rfl

/-- The vertical connection on du(v) in a product chart when the fiber
(0,1) matrix is zero. The vertical differential of Γ is its Wirtinger
derivative, so Γ need not be fiberwise holomorphic. -/
def ambient (p : Bool) (A : B × V → V →L[ℂ] V →L[ℂ] V) (Γ : B × V → V)
    (u : B → V) (v : B) (W : B × V → V) (x : B) :=
  along p W u v x - delta true (fun z => Γ (x,z)) (u x) (W (x,u x)) +
    A (x,u x) (defect p Γ u v x) (W (x,u x))

/-- The pullback computed with the explicit extension constant in z. -/
def pull (p : Bool) (A : B × V → V →L[ℂ] V →L[ℂ] V) (Γ : B × V → V)
    (u : B → V) (v : B) (w : B → V) (x : B) :=
  delta p w x v - delta true (fun z => Γ (x,z)) (u x) (w x) +
    A (x,u x) (defect p Γ u v x) (w x)

variable {W U : B × V → V} {w t : B → V}

/-- Definition 2.19, including independence of every germ of extension. -/
theorem ambient_eq_pull (hu : DifferentiableAt ℝ u x)
    (hW : DifferentiableAt ℝ W (x,u x)) (hw : (fun s => W (s,u s)) =ᶠ[𝓝 x] w)
    (p : Bool) (A : B × V → V →L[ℂ] V →L[ℂ] V) (Γ : B × V → V) (v : B) :
    ambient p A Γ u v W x = pull p A Γ u v w x := by
  have e : W (x,u x) = w x := hw.eq_of_nhds
  rw [ambient, along_eq_delta hu hW hw, e, pull]

theorem explicit_extension (hu : DifferentiableAt ℝ u x)
    (hw : DifferentiableAt ℝ w x) (p : Bool)
    (A : B × V → V →L[ℂ] V →L[ℂ] V) (Γ : B × V → V) (v : B) :
    ambient p A Γ u v (fun y => w y.1) x = pull p A Γ u v w x :=
  ambient_eq_pull hu (hw.comp (x,u x) differentiableAt_fst) EventuallyEq.rfl p A Γ v

theorem pull_eq_linearization [IsScalarTower ℝ ℂ V]
    (p : Bool) (A : B × V → V →L[ℂ] V →L[ℂ] V) (Γ : B × V → V)
    (hΓ : DifferentiableAt ℂ (fun z => Γ (x,z)) (u x)) (v : B) (w : B → V) :
    pull p A Γ u v w x = pullbackD p A Γ u v w x := by
  rw [pull, (delta_holomorphic hΓ _).1]
  rfl

theorem pullback_dbar [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
    (hu : DifferentiableAt ℂ u x) (A : B × V → V →L[ℂ] V →L[ℂ] V)
    (v : B) (w : B → V) :
    pull false A 0 u v w x = delta false w x v := by
  have h : delta false u x v = 0 := by
    rw [delta, (hu.hasFDerivAt.restrictScalars ℝ).fderiv]
    change coeff01 (fderiv ℂ u x v) (fderiv ℂ u x (Complex.I • v)) = 0
    rw [map_smul, coeff01, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel,
      smul_zero]
  simp [pull, defect, h, delta_const]

section Metric

variable {S E : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedSpace ℂ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  {h : S × E → E → E → ℂ} {σ : S → E} {s v : S}
  {W T : S × E → E} {w t : S → E}

/-- Metric identity on the total space, evaluated on the complexified
directions dσ(v) and its conjugate. -/
def Preserves (h : S × E → E → E → ℂ) (p : Bool)
    (A : S × E → E →L[ℂ] E →L[ℂ] E) (Γ Γ' : S × E → E)
    (σ : S → E) (v s : S) (W T : S × E → E) : Prop :=
  along p (fun y => h y (W y) (T y)) σ v s =
    h (s,σ s) (ambient p A Γ σ v W s) (T (s,σ s)) +
    h (s,σ s) (W (s,σ s)) (ambient (!p) A Γ' σ v T s)

/-- Corollary 2.21(i) with an arbitrary smooth section. Both extensions
of the frame coefficients may be chosen locally and independently. -/
theorem pull_metric (hσ : DifferentiableAt ℝ σ s)
    (hW : DifferentiableAt ℝ W (s,σ s)) (hT : DifferentiableAt ℝ T (s,σ s))
    (hw : (fun x => W (x,σ x)) =ᶠ[𝓝 s] w) (ht : (fun x => T (x,σ x)) =ᶠ[𝓝 s] t)
    (hh : DifferentiableAt ℝ (fun y => h y (W y) (T y)) (s,σ s))
    (p : Bool) (A : S × E → E →L[ℂ] E →L[ℂ] E) (Γ Γ' : S × E → E)
    (hm : Preserves h p A Γ Γ' σ v s W T) :
    delta p (fun x => h (x,σ x) (w x) (t x)) s v =
      h (s,σ s) (pull p A Γ σ v w s) (t s) +
      h (s,σ s) (w s) (pull (!p) A Γ' σ v t s) := by
  have hwt : (fun x => h (x,σ x) (W (x,σ x)) (T (x,σ x))) =ᶠ[𝓝 s]
      (fun x => h (x,σ x) (w x) (t x)) := by
    filter_upwards [hw,ht] with x h₁ h₂
    rw [h₁,h₂]
  have ew : W (s,σ s) = w s := hw.eq_of_nhds
  have et : T (s,σ s) = t s := ht.eq_of_nhds
  unfold Preserves at hm
  rw [along_eq_delta hσ hh hwt, ambient_eq_pull hσ hW hw, ambient_eq_pull hσ hT ht,
    ew, et] at hm
  exact hm

end Metric

end NonlinearBKNMorphism.Vertical.Derivative
