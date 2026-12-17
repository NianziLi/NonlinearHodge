import ComplexFiberBundle.Geometry.FlatBundles.PlaneFieldIrrational

/-!
# Finite-dimensional spaces of fields on the complex plane squared

Evaluation along the zero section gives eigenvectors for the transpose
of multiplication by the exponential. Their eigenvalues cannot vary on
an open set in a finite-dimensional space.
-/

noncomputable section

open Filter Topology

namespace ComplexFiberBundle.Geometry.FlatBundles.PuncturedPlaneMonodromy

private theorem exp_invariant_vanish (W : Submodule ℂ (ℂ → ℂ))
    [FiniteDimensional ℂ W]
    (hW : ∀ f ∈ W, (fun z => Complex.exp z * f z) ∈ W)
    (f : ℂ → ℂ) (hf : f ∈ W) (hc : Continuous f) (z : ℂ) : f z = 0 := by
  let T : Module.End ℂ W :=
    { toFun := fun g => ⟨fun y => Complex.exp y * g.val y, hW _ g.property⟩
      map_add' := by
        intro g k
        apply Subtype.ext
        funext y
        exact mul_add _ _ _
      map_smul' := by
        intro c g
        apply Subtype.ext
        funext y
        exact mul_left_comm _ _ _ }
  let D : Module.End ℂ (Module.Dual ℂ W) := T.dualMap
  let ev (y : ℂ) : Module.Dual ℂ W :=
    { toFun := fun g => g.val y
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hev (y : ℂ) (hy : f y ≠ 0) : D.HasEigenvalue (Complex.exp y) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := ev y)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · apply LinearMap.ext
      intro g
      rfl
    · intro h
      exact hy (LinearMap.congr_fun h ⟨f,hf⟩)
  by_contra hn
  have hfin := D.finite_hasEigenvalue
  have hcl : IsClosed ({c | D.HasEigenvalue c} \ {Complex.exp z}) :=
    hfin.sdiff.isClosed
  have hout := (Complex.continuous_exp.continuousAt (x := z)).preimage_mem_nhds
    (hcl.isOpen_compl.mem_nhds (show Complex.exp z ∈
      ({c | D.HasEigenvalue c} \ {Complex.exp z})ᶜ by simp))
  have heq : Complex.exp =ᶠ[𝓝 z] fun _ => Complex.exp z := by
    filter_upwards [hc.continuousAt.eventually_ne hn, hout] with y hy ho
    by_contra hne
    exact ho ⟨hev y hy, hne⟩
  exact Complex.exp_ne_zero z ((Complex.hasDerivAt_exp z).unique
    ((hasDerivAt_const z (Complex.exp z)).congr_of_eventuallyEq heq))

private theorem zero_section (V : Submodule ℂ ((ℂ × ℂ) → ℂ × ℂ))
    [FiniteDimensional ℂ V] (hhol : ∀ v ∈ V, Differentiable ℂ v)
    (hM : ∀ v ∈ V, ∃ u ∈ V, ∀ z w : ℂ,
      u (z, Complex.exp z * w) =
        ((v (z,w)).1, Complex.exp z * (w * (v (z,w)).1 + (v (z,w)).2)))
    (v : (ℂ × ℂ) → ℂ × ℂ) (hv : v ∈ V) (z : ℂ) : (v (z,0)).2 = 0 := by
  let restriction : V →ₗ[ℂ] ℂ → ℂ :=
    { toFun := fun u y => (u.val (y,0)).2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hW : ∀ f ∈ LinearMap.range restriction,
      (fun y => Complex.exp y * f y) ∈ LinearMap.range restriction := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨u, hu, he⟩ := hM _ g.property
    refine ⟨⟨u,hu⟩, ?_⟩
    funext y
    change (u (y,0)).2 = Complex.exp y * (g.val (y,0)).2
    simpa using congrArg Prod.snd (he y 0)
  exact exp_invariant_vanish (LinearMap.range restriction) hW
    (fun y => (v (y,0)).2) ⟨⟨v,hv⟩,rfl⟩
    ((hhol v hv).continuous.comp (continuous_id.prodMk continuous_const)).snd z

/-- A finite-dimensional space of entire vector fields invariant under
pushforward by the map `(z,w) ↦ (z,exp z * w)` and the indicated translations
has no nonzero element. Only forward invariance is used. -/
theorem fields_vanish (V : Submodule ℂ ((ℂ × ℂ) → ℂ × ℂ))
    [FiniteDimensional ℂ V] (hhol : ∀ v ∈ V, Differentiable ℂ v)
    (hM : ∀ v ∈ V, ∃ u ∈ V, ∀ z w : ℂ,
      u (z, Complex.exp z * w) =
        ((v (z,w)).1, Complex.exp z * (w * (v (z,w)).1 + (v (z,w)).2)))
    (hT : ∀ (m n : ℤ), ∀ v ∈ V, ∃ u ∈ V, ∀ z w : ℂ,
      u (z, w + ((m : ℂ) + (n : ℂ) * (↑(Real.sqrt 2) : ℂ))) = v (z,w)) :
    ∀ v ∈ V, v = 0 := by
  have hsnd (v : (ℂ × ℂ) → ℂ × ℂ) (hv : v ∈ V) (z w : ℂ) : (v (z,w)).2 = 0 := by
    refine zero_of_translates (f := fun t => (v (z,t)).2) ?_ ?_ w
    · exact ((hhol v hv).comp (differentiable_const z |>.prodMk differentiable_id)).snd
    intro m n
    obtain ⟨u, hu, he⟩ := hT m n v hv
    rw [← he, neg_add_cancel]
    exact zero_section V hhol hM u hu z
  have hfst (v : (ℂ × ℂ) → ℂ × ℂ) (hv : v ∈ V) (z w : ℂ) (hw : w ≠ 0) :
      (v (z,w)).1 = 0 := by
    obtain ⟨u, hu, he⟩ := hM v hv
    have eq := hsnd u hu z (Complex.exp z * w)
    rw [he, hsnd v hv z w, add_zero] at eq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left
      (Complex.exp_ne_zero z))).resolve_left hw
  intro v hv
  funext p
  obtain ⟨z,w⟩ := p
  refine Prod.ext ?_ (hsnd v hv z w)
  change (v (z,w)).1 = 0
  by_cases hw : w = 0
  · subst w
    obtain ⟨g, hg, hg'⟩ := hT 1 0 v hv
    exact (congrArg Prod.fst (hg' z 0)).symm.trans
      (hfst g hg z _ (by simp))
  exact hfst v hv z w hw

end ComplexFiberBundle.Geometry.FlatBundles.PuncturedPlaneMonodromy

