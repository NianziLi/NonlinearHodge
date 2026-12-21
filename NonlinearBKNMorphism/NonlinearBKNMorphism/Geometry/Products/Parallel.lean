import NonlinearBKNMorphism.Geometry.Products.Comoment

/-!
# Parallelism of the comoment

Use a local frame of Hamiltonian fields, modeled on a normed space L.
An intrinsic bracket with a horizontal lift has two terms. The action on
the field coefficients differentiates the base-dependent test section.
The action on the lift coefficient is purely vertical. In particular, a
pulled-back test section need not descend to a section on the base.
-/
noncomputable section

namespace NonlinearBKNMorphism.Products

variable {S B E F L : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- Horizontal derivative of a function or of a vector-valued coefficient. -/
def along (Γ : B × E → B →L[ℝ] E) (g : B × E → F) (x : B × E) (v : B) :=
  fderiv ℝ g x (v, Γ x v)

/-- Vertical component of the bracket with a lifted constant base field. -/
def bracket (Γ : B × E → B →L[ℝ] E) (g : B × E → E) (x : B × E) (v : B) :=
  along Γ g x v - fderiv ℝ (fun y => Γ (x.1,y) v) x.2 (g x)

variable {π : S → B} {s : S} {e : E} {Γ : B × E → B →L[ℝ] E}

theorem pull_along (hπ : DifferentiableAt ℝ π s)
    {g : B × E → F} (hg : DifferentiableAt ℝ g (π s,e)) (v : S) :
    along (realPull π Γ) (g ∘ overMap π) (s,e) v =
      along Γ g (π s,e) (fderiv ℝ π s v) := by
  have hm : DifferentiableAt ℝ (overMap π) (s,e) :=
    (hπ.comp (f := Prod.fst) (s,e) differentiableAt_fst).prodMk differentiableAt_snd
  unfold along
  rw [fderiv_comp _ (show DifferentiableAt ℝ g (overMap π (s,e)) from hg) hm,
    ContinuousLinearMap.comp_apply, pull_lift hπ]
  rfl

theorem pull_bracket (hπ : DifferentiableAt ℝ π s)
    {g : B × E → E} (hg : DifferentiableAt ℝ g (π s,e)) (v : S) :
    bracket (realPull π Γ) (g ∘ overMap π) (s,e) v =
      bracket Γ g (π s,e) (fderiv ℝ π s v) := by
  unfold bracket
  rw [pull_along hπ hg]
  rfl

/-- Leibniz rule for an arbitrary local test section in the new frame. -/
theorem along_test {A : B × E → L →L[ℝ] F} {x : B × E} {u : B → L}
    (hA : DifferentiableAt ℝ A x) (hu : DifferentiableAt ℝ u x.1) (v : B) :
    along Γ (fun y => A y (u y.1)) x v =
      along Γ (fun y => A y (u x.1)) x v + A x (fderiv ℝ u x.1 v) := by
  have hv := (hu.hasFDerivAt.comp (f := Prod.fst) x hasFDerivAt_fst)
  have h := hA.hasFDerivAt.clm_apply hv
  have h' := hA.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (u x.1) x)
  unfold along
  simp only [Function.comp_apply] at h
  rw [h.fderiv, h'.fderiv]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, add_comm]

theorem bracket_test {A : B × E → L →L[ℝ] E} {x : B × E} {u : B → L}
    (hA : DifferentiableAt ℝ A x) (hu : DifferentiableAt ℝ u x.1) (v : B) :
    bracket Γ (fun y => A y (u y.1)) x v =
      bracket Γ (fun y => A y (u x.1)) x v + A x (fderiv ℝ u x.1 v) := by
  unfold bracket
  rw [along_test hA hu]
  abel

/-- Lemma 5.25 (3). The two hypotheses are the bracket and parallelism
identities on the original chart applied only to *constant* tests.
The coefficient `D a` describes the connection on those tests along dπ v.
The conclusion treats every differentiable family of fields upstairs. -/
theorem pull_parallel (hπ : DifferentiableAt ℝ π s)
    {A : B × E → L →L[ℝ] E} {μ : B × E → L →L[ℝ] ℝ}
    (hA : DifferentiableAt ℝ A (π s,e)) (hμ : DifferentiableAt ℝ μ (π s,e))
    (v : S) (D : L → L)
    (hb : ∀ a, bracket Γ (fun y => A y a) (π s,e) (fderiv ℝ π s v) = A (π s,e) (D a))
    (hp : ∀ a, along Γ (fun y => μ y a) (π s,e) (fderiv ℝ π s v) = μ (π s,e) (D a))
    {u : S → L} (hu : DifferentiableAt ℝ u s) :
    let cov := D (u s) + fderiv ℝ u s v
    bracket (realPull π Γ) (fun y => A (overMap π y) (u y.1)) (s,e) v = A (π s,e) cov ∧
    along (realPull π Γ) (fun y => μ (overMap π y) (u y.1)) (s,e) v = μ (π s,e) cov := by
  have hm : DifferentiableAt ℝ (overMap π) (s,e) :=
    (hπ.comp (f := Prod.fst) (s,e) differentiableAt_fst).prodMk differentiableAt_snd
  have h1 := hA.comp (f := overMap π) (s,e) hm
  have h2 := hμ.comp (f := overMap π) (s,e) hm
  constructor
  · refine (bracket_test (Γ := realPull π Γ) h1 hu v).trans ?_
    rw [map_add]
    apply congrArg (· + A (π s,e) (fderiv ℝ u s v))
    exact (pull_bracket (Γ := Γ) hπ (g := fun y => A y (u s))
      (hA.clm_apply (differentiableAt_const _)) v).trans (hb _)
  · refine (along_test (Γ := realPull π Γ) h2 hu v).trans ?_
    rw [map_add]
    apply congrArg (· + μ (π s,e) (fderiv ℝ u s v))
    exact (pull_along (Γ := Γ) hπ (g := fun y => μ y (u s))
      (hμ.clm_apply (differentiableAt_const _)) v).trans (hp _)

section Product

variable {Δ : B × F → B →L[ℝ] F} {b : B} {f : F}

def sumLift (Γ : B × E → B →L[ℝ] E) (Δ : B × F → B →L[ℝ] F) (x : B × E × F) :=
  (Γ (x.1,x.2.1)).prod (Δ (x.1,x.2.2))

def paired (a : B × E → E) (c : B × F → F) (x : B × E × F) :=
  (a (x.1,x.2.1), c (x.1,x.2.2))

private theorem pair_along {a : B × E → E} {c : B × F → F}
    (ha : DifferentiableAt ℝ a (b,e)) (hc : DifferentiableAt ℝ c (b,f)) (v : B) :
    along (sumLift Γ Δ) (paired a c) (b,e,f) v =
      (along Γ a (b,e) v, along Δ c (b,f) v) := by
  let i : B × E × F →L[ℝ] B × E := (ContinuousLinearMap.fst ℝ B (E × F)).prod
    ((ContinuousLinearMap.fst ℝ E F).comp (ContinuousLinearMap.snd ℝ B (E × F)))
  let j : B × E × F →L[ℝ] B × F := (ContinuousLinearMap.fst ℝ B (E × F)).prod
    ((ContinuousLinearMap.snd ℝ E F).comp (ContinuousLinearMap.snd ℝ B (E × F)))
  have hp := (ha.hasFDerivAt.comp (f := i) (b,e,f) i.hasFDerivAt).prodMk
    (hc.hasFDerivAt.comp (f := j) (b,e,f) j.hasFDerivAt)
  exact DFunLike.congr_fun hp.fderiv (v,sumLift Γ Δ (b,e,f) v)

theorem product_bracket {a : B × E → E} {c : B × F → F}
    (ha : DifferentiableAt ℝ a (b,e)) (hc : DifferentiableAt ℝ c (b,f)) (v : B)
    (hΓ : DifferentiableAt ℝ (fun y => Γ (b,y) v) e)
    (hΔ : DifferentiableAt ℝ (fun y => Δ (b,y) v) f) :
    bracket (sumLift Γ Δ) (paired a c) (b,e,f) v =
      (bracket Γ a (b,e) v, bracket Δ c (b,f) v) := by
  have hd := (hΓ.hasFDerivAt.comp (f := Prod.fst) (e,f) hasFDerivAt_fst).prodMk
    (hΔ.hasFDerivAt.comp (f := Prod.snd) (e,f) hasFDerivAt_snd)
  unfold bracket
  rw [pair_along ha hc]
  exact congrArg (fun y => (along Γ a (b,e) v, along Δ c (b,f) v) - y)
    (DFunLike.congr_fun hd.fderiv (a (b,e),c (b,f)))

/-- The derivative of a split Hamiltonian is parallel whenever the
two component Hamiltonians are parallel. -/
theorem product_parallel {h : B × E → ℝ} {k : B × F → ℝ}
    (hh : DifferentiableAt ℝ h (b,e)) (hk : DifferentiableAt ℝ k (b,f))
    (v : B) (p q : ℝ) (h₁ : along Γ h (b,e) v = p) (h₂ : along Δ k (b,f) v = q) :
    along (sumLift Γ Δ) (fun y => h (y.1,y.2.1) + k (y.1,y.2.2)) (b,e,f) v = p + q := by
  let i : B × E × F →L[ℝ] B × E := (ContinuousLinearMap.fst ℝ B (E × F)).prod
    ((ContinuousLinearMap.fst ℝ E F).comp (ContinuousLinearMap.snd ℝ B (E × F)))
  let j : B × E × F →L[ℝ] B × F := (ContinuousLinearMap.fst ℝ B (E × F)).prod
    ((ContinuousLinearMap.snd ℝ E F).comp (ContinuousLinearMap.snd ℝ B (E × F)))
  have hp := (hh.hasFDerivAt.comp (f := i) (b,e,f) i.hasFDerivAt).fun_add
    (hk.hasFDerivAt.comp (f := j) (b,e,f) j.hasFDerivAt)
  rw [← h₁, ← h₂]
  exact DFunLike.congr_fun hp.fderiv (v,sumLift Γ Δ (b,e,f) v)

end Product
end NonlinearBKNMorphism.Products
