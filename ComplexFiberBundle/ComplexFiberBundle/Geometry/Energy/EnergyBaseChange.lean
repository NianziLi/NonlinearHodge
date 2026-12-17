import ComplexFiberBundle.Geometry.Energy.SemisimpleEnergy

/-! # Base change of the energy and the symplectic lift in flat product charts -/

noncomputable section
open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

variable {P S V : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Pull back a family of energies along the base map, keeping the flat
fiber coordinate fixed. -/
def pullEnergy (g : P → S) (E : S × V → ℝ) (p : P × V) : ℝ := E (g p.1,p.2)

private theorem d_pullEnergy (g : P → S) (E : S × V → ℝ) (p : P) (x : V)
    (hg : DifferentiableAt ℝ g p) (hE : DifferentiableAt ℝ E (g p,x)) (w : P × V) :
    fderiv ℝ (pullEnergy g E) (p,x) w =
      fderiv ℝ E (g p,x) (fderiv ℝ g p w.1,w.2) := by
  have hg' := hg.hasFDerivAt.comp (p,x) (ContinuousLinearMap.fst ℝ P V).hasFDerivAt
  have hd := hg'.prodMk (ContinuousLinearMap.snd ℝ P V).hasFDerivAt
  exact congrArg (fun a : P × V →L[ℝ] ℝ => a w)
    (hE.hasFDerivAt.comp (p,x) hd).fderiv

/-- The first fiber derivative of the energy is unchanged by pullback
in the base. -/
theorem fderiv_pullEnergy_vertical (g : P → S) (E : S × V → ℝ) (p : P) (x v : V)
    (hg : DifferentiableAt ℝ g p) (hE : DifferentiableAt ℝ E (g p,x)) :
    fderiv ℝ (pullEnergy g E) (p,x) (0,v) = fderiv ℝ E (g p,x) (0,v) := by
  rw [d_pullEnergy g E p x hg hE (0,v)]
  simp

theorem energyRate_pullback (g : P → S) (E : S × V → ℝ) (p μ : P) (x : V)
    (hg : DifferentiableAt ℝ g p) (hE : DifferentiableAt ℝ E (g p,x)) :
    energyRate (pullEnergy g E) p μ x = energyRate E (g p) (fderiv ℝ g p μ) x :=
  d_pullEnergy g E p x hg hE (μ,0)

private theorem vertical_hessian (E : S × V → ℝ) (s : S) (x a : V) (w : S × V)
    (hE : ContDiffAt ℝ 2 E (s,x)) :
    fderiv ℝ (fun z => fderiv ℝ E (s,z) w) x a =
      fderiv ℝ (fderiv ℝ E) (s,x) (0,a) w := by
  have h := ((hE.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have incl := (hasFDerivAt_const (𝕜 := ℝ) s x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have hd := (h.comp x incl).clm_apply (hasFDerivAt_const (𝕜 := ℝ) w x)
  have hh : HasFDerivAt (fun z => fderiv ℝ E (s,z) w) _ x := hd
  rw [hh.fderiv]
  simp

/-- Mixed and vertical components of the Levi form pull back along g.
Only complex linearity of its differential at the point is needed. -/
theorem leviForm_pullback_vertical (g : P → S) (E : S × V → ℝ)
    (I : P →ₗ[ℝ] P) (J : S →ₗ[ℝ] S) (A : V →ₗ[ℝ] V)
    (p : P) (x a : V) (w : P × V)
    (hg : ContDiffAt ℝ 2 g p) (hE : ContDiffAt ℝ 2 E (g p,x))
    (hol : ∀ u, fderiv ℝ g p (I u) = J (fderiv ℝ g p u)) :
    leviForm (pullEnergy g E) I A (p,x) w (0,a) =
      leviForm E J A (g p,x) (fderiv ℝ g p w.1,w.2) (0,a) := by
  have hp : ContDiffAt ℝ 2 (pullEnergy g E) (p,x) :=
    hE.comp (p,x) ((hg.comp (p,x) contDiffAt_fst).prodMk contDiffAt_snd)
  have near : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ E (g p,z) := by
    have hIncl : ContinuousAt (fun z : V => (g p,z)) x := continuousAt_const.prodMk continuousAt_id
    exact (hIncl.tendsto.eventually (hE.eventually (by simp))).mono
      fun _ h => h.differentiableAt (by norm_num)
  have dg := hg.differentiableAt (by norm_num)
  have eqh (b : V) (v : P × V) :
      fderiv ℝ (fderiv ℝ (pullEnergy g E)) (p,x) (0,b) v =
        fderiv ℝ (fderiv ℝ E) (g p,x) (0,b) (fderiv ℝ g p v.1,v.2) := by
    rw [← vertical_hessian _ _ _ _ _ hp, ← vertical_hessian _ _ _ _ _ hE]
    have germ : (fun z => fderiv ℝ (pullEnergy g E) (p,z) v) =ᶠ[𝓝 x]
        (fun z => fderiv ℝ E (g p,z) (fderiv ℝ g p v.1,v.2)) :=
      near.mono fun z hz => d_pullEnergy g E p z dg hz v
    rw [germ.fderiv_eq]
  simp only [leviForm, productJ, map_zero]
  rw [(hp.isSymmSndFDerivAt (by simp)).eq w (0,A a),
    (hE.isSymmSndFDerivAt (by simp)).eq _ (0,A a), eqh, eqh]
  simp [hol]

/-- The energy identity for a family pulled back by a holomorphic base
map. The horizontal lift is defined by orthogonality on the new family.
The CTW identities and Hitchin's fiber potential are used on the original
family at the tangent vector obtained by differentiating the base map. -/
theorem twisted_reconstruction_pullback (g : P → S) (E : S × V → ℝ) (φ : V → ℂ)
    (I : P →ₗ[ℝ] P) (J : S →ₗ[ℝ] S) (A B : V →ₗ[ℝ] V)
    (p μ : P) (x u θ : V)
    (hg : ContDiffAt ℝ 2 g p) (hE : ContDiffAt ℝ 2 E (g p,x))
    (hol : ∀ a, fderiv ℝ g p (I a) = J (fderiv ℝ g p a))
    (hφ : DifferentiableAt ℝ φ x) (hA : ∀ v, A (A v) = -v)
    (orthA : ∀ a b, @inner ℝ V _ (A a) (A b) = @inner ℝ V _ a b)
    (fiber : ∀ a b, leviForm E J A (g p,x) (0,a) (0,b) = @inner ℝ V _ (A a) b)
    (horizontal : ∀ v, leviForm (pullEnergy g E) I A (p,x) (μ,-u) (0,v) = 0)
    (hamiltonian : ∀ v, fderiv ℝ φ x v = hamiltonianForm A B θ v)
    (energy₁ : energyRate E (g p) (fderiv ℝ g p μ) =ᶠ[𝓝 x] fun z => 4 * (φ z).re)
    (energy₂ : energyRate E (g p) (J (fderiv ℝ g p μ)) =ᶠ[𝓝 x] fun z => -4 * (φ z).im) :
    u = (2 * Real.sqrt 2) • HitchinTwist.inverse A B θ := by
  apply twisted_reconstruction E φ J A B (g p) (fderiv ℝ g p μ) x u θ
    hE hφ hA orthA fiber _ hamiltonian energy₁ energy₂
  intro v
  rw [← leviForm_pullback_vertical g E I J A p x v (μ,-u) hg hE hol]
  exact horizontal v

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
