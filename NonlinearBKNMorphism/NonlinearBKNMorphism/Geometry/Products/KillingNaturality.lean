import NonlinearBKNMorphism.Geometry.Subfibrations.AdaptedMatrix
import NonlinearBKNMorphism.Geometry.HarmonicMetric.Isotropy

/-!
# Naturality of the Killing equation

The coordinate norm need not come from the metric. Two independent
maps suffice for an orthogonal sum, provided their joint differential
is injective. Regularity of the lifted vector field is then a consequence
of the two differential equations.
-/

noncomputable section
namespace NonlinearBKNMorphism.HarmonicMetric

open Filter VectorField
open scoped ContDiff Topology

variable {D E F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Lie differentiation on constant extensions, in any real normed model. -/
def metricLieReal (g : E → E → E → ℝ) (W : E → E) (p u v : E) : ℝ :=
  fderiv ℝ (fun q => g q u v) p (W p) -
    g p (lieBracket ℝ W (fun _ => u) p) v -
    g p u (lieBracket ℝ W (fun _ => v) p)

theorem metricLieReal_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (g : V → V → V → ℝ) (W : V → V) (p u v : V) :
    metricLieReal g W p u v = metricLie g W p u v := rfl

private theorem reflected [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
    {A : D → D →L[ℝ] E} {W : D → D} {z : D}
    (hA : DifferentiableAt ℝ A z) (hi : Function.Injective (A z))
    (hW : DifferentiableAt ℝ (fun y => A y (W y)) z) : DifferentiableAt ℝ W z := by
  let _ := FiniteDimensional.completeSpace ℝ D
  obtain ⟨l,hl⟩ := Subfibrations.Adapted.choose_split _ hi
  let M (y : D) := l.comp (A y)
  have hM : DifferentiableAt ℝ M z := (differentiableAt_const l).clm_comp hA
  have inv : (M z).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ D,ContinuousLinearMap.ext fun a => (hl a).symm⟩
  have hN := ((inv.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero).comp z hM
  apply (hN.clm_apply (l.differentiableAt.comp z hW)).congr_of_eventuallyEq
  filter_upwards [hM.continuousAt.eventually inv.eventually_nhds] with y hy
  exact (hy.inverse_apply_eq.mpr rfl).symm

def pulledMetric (g : E → E →L[ℝ] E →L[ℝ] ℝ) (f : D → E) (y a b : D) :=
  g (f y) (fderiv ℝ f y a) (fderiv ℝ f y b)

private theorem pulled_diff {g : E → E →L[ℝ] E →L[ℝ] ℝ} {f : D → E} {z : D}
    (hg : DifferentiableAt ℝ g (f z)) (hf : ContDiffAt ℝ 2 f z) (a b : D) :
    DifferentiableAt ℝ (fun y => pulledMetric g f y a b) z := by
  have hd := (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  exact ((hg.comp z (hf.differentiableAt (by simp))).clm_apply
    (hd.clm_apply (differentiableAt_const a))).clm_apply (hd.clm_apply (differentiableAt_const b))

/-- Naturality under a real C² map and related differentiable fields.
No inverse or dimension hypothesis is needed for this identity. -/
theorem metricLieReal_pull (g : E → E →L[ℝ] E →L[ℝ] ℝ) (f : D → E)
    (X : E → E) (W : D → D) (z : D)
    (hg : DifferentiableAt ℝ g (f z)) (hf : ContDiffAt ℝ 2 f z)
    (hx : DifferentiableAt ℝ X (f z)) (hW : DifferentiableAt ℝ W z)
    (hw : ∀ᶠ y in 𝓝 z, fderiv ℝ f y (W y) = X (f y)) (a b : D) :
    metricLieReal (pulledMetric g f) W z a b =
      metricLieReal (fun q a b => g q a b) X (f z) (fderiv ℝ f z a) (fderiv ℝ f z b) := by
  have d := hf.differentiableAt (by simp)
  have hd := (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have chain (u : D) :
      fderiv ℝ X (f z) (fderiv ℝ f z u) =
        fderiv ℝ f z (fderiv ℝ W z u) + fderiv ℝ (fderiv ℝ f) z (W z) u := by
    have e : (fun y => fderiv ℝ f y (W y)) =ᶠ[𝓝 z] X ∘ f := hw
    have p := e.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_clm_apply hd hW,fderiv_comp z hx d] at p
    rw [(hf.isSymmSndFDerivAt (by simp)).eq (W z) u]
    exact DFunLike.congr_fun p.symm u
  have h (u : D) := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) u z)
  have p := ((hg.hasFDerivAt.comp z d.hasFDerivAt).clm_apply (h a)).clm_apply (h b)
  have q := (hg.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ)
    (fderiv ℝ f z a) (f z))).clm_apply (hasFDerivAt_const (𝕜 := ℝ) (fderiv ℝ f z b) (f z))
  rw [metricLieReal,metricLieReal]
  unfold pulledMetric
  change fderiv ℝ (fun y => (g ∘ f) y (fderiv ℝ f y a) (fderiv ℝ f y b)) z (W z) - _ - _ = _
  rw [p.fderiv,q.fderiv,← hw.self_of_nhds]
  simp only [lieBracket,fderiv_const_apply,zero_apply,zero_sub,map_neg,
    add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    map_zero,zero_add,Function.comp_apply,chain,map_add,neg_apply]
  abel

/-- Orthogonal sum of the two pullback identities at a joint immersion. -/
theorem metricLieReal_pair_eq [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (h : F → F →L[ℝ] F →L[ℝ] ℝ)
    (f : D → E) (r : D → F) (X : E → E) (Y : F → F) (W : D → D)
    (k : D → D → D → ℝ) (z : D)
    (hg : DifferentiableAt ℝ g (f z)) (hh : DifferentiableAt ℝ h (r z))
    (hf : ContDiffAt ℝ 2 f z) (hr : ContDiffAt ℝ 2 r z)
    (hx : DifferentiableAt ℝ X (f z)) (hy : DifferentiableAt ℝ Y (r z))
    (hi : Function.Injective ((fderiv ℝ f z).prod (fderiv ℝ r z)))
    (hw : ∀ᶠ y in 𝓝 z, fderiv ℝ f y (W y) = X (f y) ∧ fderiv ℝ r y (W y) = Y (r y) ∧
      ∀ a b, k y a b = g (f y) (fderiv ℝ f y a) (fderiv ℝ f y b) +
        h (r y) (fderiv ℝ r y a) (fderiv ℝ r y b)) (a b : D) :
    metricLieReal k W z a b =
      metricLieReal (fun q a b => g q a b) X (f z) (fderiv ℝ f z a) (fderiv ℝ f z b) +
      metricLieReal (fun q a b => h q a b) Y (r z) (fderiv ℝ r z a) (fderiv ℝ r z b) := by
  have df := hf.differentiableAt (by simp)
  have dr := hr.differentiableAt (by simp)
  have hW : DifferentiableAt ℝ W z := by
    rw [← df.fderiv_prodMk dr] at hi
    apply reflected (((hf.prodMk hr).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero) hi
    apply ((hx.comp z df).prodMk (hy.comp z dr)).congr_of_eventuallyEq
    filter_upwards [hf.eventually (by simp),hr.eventually (by simp),hw] with y hf' hr' h
    rw [(hf'.differentiableAt (by simp)).fderiv_prodMk (hr'.differentiableAt (by simp))]
    exact Prod.ext h.1 h.2.1
  have p := metricLieReal_pull g f X W z hg hf hx hW (hw.mono fun _ e => e.1) a b
  have q := metricLieReal_pull h r Y W z hh hr hy hW (hw.mono fun _ e => e.2.1) a b
  have ek : (fun y => k y a b) =ᶠ[𝓝 z] fun y => pulledMetric g f y a b + pulledMetric h r y a b :=
    hw.mono fun _ e => e.2.2 a b
  rw [← p,← q,metricLieReal,metricLieReal,metricLieReal,ek.fderiv_eq,
    fderiv_fun_add (pulled_diff hg hf a b) (pulled_diff hh hr a b),
    add_apply,hw.self_of_nhds.2.2,hw.self_of_nhds.2.2]
  unfold pulledMetric
  abel

theorem metricLieReal_pair [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (h : F → F →L[ℝ] F →L[ℝ] ℝ)
    (f : D → E) (r : D → F) (X : E → E) (Y : F → F) (W : D → D)
    (k : D → D → D → ℝ) (z : D)
    (hg : DifferentiableAt ℝ g (f z)) (hh : DifferentiableAt ℝ h (r z))
    (hf : ContDiffAt ℝ 2 f z) (hr : ContDiffAt ℝ 2 r z)
    (hx : DifferentiableAt ℝ X (f z)) (hy : DifferentiableAt ℝ Y (r z))
    (hi : Function.Injective ((fderiv ℝ f z).prod (fderiv ℝ r z)))
    (hw : ∀ᶠ y in 𝓝 z, fderiv ℝ f y (W y) = X (f y) ∧ fderiv ℝ r y (W y) = Y (r y) ∧
      ∀ a b, k y a b = g (f y) (fderiv ℝ f y a) (fderiv ℝ f y b) +
        h (r y) (fderiv ℝ r y a) (fderiv ℝ r y b))
    (hk₁ : ∀ a b, metricLieReal (fun q a b => g q a b) X (f z) a b = 0)
    (hk₂ : ∀ a b, metricLieReal (fun q a b => h q a b) Y (r z) a b = 0) :
    ∀ a b, metricLieReal k W z a b = 0 := by
  intro a b
  rw [metricLieReal_pair_eq g h f r X Y W k z hg hh hf hr hx hy hi hw,hk₁,hk₂,add_zero]

end NonlinearBKNMorphism.HarmonicMetric
