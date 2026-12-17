import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinHodgeSplit
import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinOrbitSlice

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.HitchinSlice
namespace ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl
variable {W U F : Type*}
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (D : HilbertDeformation (𝕜 := ℂ) W U F)


/-- Local equality of the zero locus allows one to restrict to an open
stable locus. Only the equation in a neighborhood of the origin matters. -/
theorem polynomial_solution_product [CompleteSpace F]
    (B : U →L[ℂ] U →L[ℂ] F)
    (solution : U → Prop) (act : W × U → U)
    (eqn : ∀ᶠ y in 𝓝 (0 : U), solution y ↔ D.residual y + B y y = 0)
    (invariant : ∀ᶠ p in 𝓝 (0 : W × U), solution (act p) ↔ solution p.2)
    (identity : ∀ y, act (0,y) = y)
    (smooth : ContDiffAt ℂ 2 act 0)
    (actionD : HasFDerivAt act (D.gauge.coprod (ContinuousLinearMap.id ℂ U)) 0) :
    Nonempty (SolutionProduct 2 act solution 0 D.harmonicInclusion) := by
  let T := D.harmonicInclusion.coprod D.Normal.subtypeL
  let R (p : D.Harmonic × D.Normal) := D.residual (T p) + B (T p) (T p)
  have smoothR : ContDiffAt ℂ 2 R 0 :=
    ((D.residual.contDiff.comp T.contDiff).add
      ((B.contDiff.comp T.contDiff).clm_apply T.contDiff)).contDiffAt
  have dR : HasFDerivAt R (D.normalResidual.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℂ D.Harmonic D.Normal)) 0 := by
    have d := (D.residual.hasFDerivAt.comp 0 T.hasFDerivAt).add
      ((B.hasFDerivAt.comp 0 T.hasFDerivAt).clm_apply T.hasFDerivAt)
    apply d.congr_fderiv
    apply ContinuousLinearMap.ext
    intro p
    change D.residual (T p) + (B (T 0) (T p) + B (T p) (T 0)) =
      D.normalResidual p.2
    simp only [map_zero,zero_apply,add_zero]
    change D.residual (D.harmonicInclusion p.1 + (p.2 : U)) = _
    have hh : D.residual (D.harmonicInclusion p.1) = 0 := p.1.val.property
    rw [map_add,hh,zero_add,D.normalResidual_apply]
  let I := (ContinuousLinearMap.fst ℂ W (D.Harmonic × D.Normal)).prod
    (T.comp (ContinuousLinearMap.snd ℂ W (D.Harmonic × D.Normal)))
  have smoothAct : ContDiffAt ℂ 2 act (I 0) := by rw [map_zero]; exact smooth
  have dAct : HasFDerivAt act (D.gauge.coprod (ContinuousLinearMap.id ℂ U)) (I 0) := by
    rw [map_zero]; exact actionD
  have dChart : HasFDerivAt (fun p => act (p.1,T p.2)) D.coordinates.toContinuousLinearMap 0 := by
    apply (dAct.comp 0 I.hasFDerivAt).congr_fderiv
    apply ContinuousLinearMap.ext
    intro p
    change D.gauge p.1 + (D.harmonicInclusion p.2.1 + (p.2.2 : U)) = D.coordinates p
    rw [D.coordinates_apply,add_assoc]
  have equation : ∀ᶠ p : W × D.Harmonic × D.Normal in 𝓝 0,
      solution (act (p.1,T p.2)) ↔ R p.2 = 0 := by
    have hi : Tendsto I (𝓝 0) (𝓝 0) := by simpa only [map_zero] using I.continuous.tendsto 0
    have ht : Tendsto (fun p : W × D.Harmonic × D.Normal => T p.2) (𝓝 0) (𝓝 0) := by
      change Tendsto (T.comp (ContinuousLinearMap.snd ℂ W (D.Harmonic × D.Normal))) (𝓝 0) (𝓝 0)
      simpa only [map_zero] using (T.comp (ContinuousLinearMap.snd ℂ W
        (D.Harmonic × D.Normal))).continuous.tendsto 0
    filter_upwards [hi.eventually invariant,ht.eventually eqn] with p hp hq
    exact hp.trans hq
  have he : D.coordinates.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inr ℂ W (D.Harmonic × D.Normal)).comp
        (ContinuousLinearMap.inl ℂ D.Harmonic D.Normal)) = D.harmonicInclusion := by
    ext u
    change D.coordinates (0,(u,0)) = D.harmonicInclusion u
    rw [D.coordinates_apply]
    simp
  have hs := exists_solution_product (n := 2) (by norm_num) act T solution R D.normalResidual
    (by change R 0 = 0; simp [R]) smoothR dR D.coordinates (smoothAct.comp 0 I.contDiff.contDiffAt)
    dChart equation (Eventually.of_forall fun p => identity _)
  rw [he] at hs
  simpa only [show ((0,0) : D.Harmonic × D.Normal) = 0 from rfl,map_zero] using hs


private lemma chart_of_open_homeo {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {V : Set A} {O : Set B} (hV : IsOpen V) (hO : IsOpen O)
    (x : V) (e : V ≃ₜ O) :
    ∃ c : OpenPartialHomeomorph B A,
      c.target = V ∧ c.source = O ∧
      (∀ u : V, c.symm u = e u) ∧ (∀ z : O, c z = e.symm z) := by
  classical
  let f (z : B) := if h : z ∈ O then (e.symm ⟨z,h⟩).val else x.val
  let g (u : A) := if h : u ∈ V then (e ⟨u,h⟩).val else (e x).val
  have hf (z : O) : f z.val = (e.symm z).val := dite_eq_left z.property
  have hg (u : V) : g u.val = (e u).val := dite_eq_left u.property
  let c : OpenPartialHomeomorph B A :=
    { toFun := f
      invFun := g
      source := O
      target := V
      map_source' := fun z hz => by rw [show f z = _ from hf ⟨z,hz⟩]; exact (e.symm _).property
      map_target' := fun u hu => by rw [show g u = _ from hg ⟨u,hu⟩]; exact (e _).property
      left_inv' := fun z hz => by
        rw [show f z = _ from hf ⟨z,hz⟩,hg,e.apply_symm_apply]
      right_inv' := fun u hu => by
        rw [show g u = _ from hg ⟨u,hu⟩,hf,e.symm_apply_apply]
      open_source := hO
      open_target := hV
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        rw [show O.domRestrict f = fun z => (e.symm z).val from funext hf]
        exact e.symm.continuous.subtype_val
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        rw [show V.domRestrict g = fun u => (e u).val from funext hg]
        exact e.continuous.subtype_val }
  exact ⟨c,rfl,rfl,hg,hf⟩

variable {Q : Type*} [Group Q] [TopologicalSpace Q]

/-- Local chart on the actual orbit quotient. Inverse coordinates are
represented by the computed holomorphic slice. The forward coordinates
extend to a smooth map on the entire ambient germ. -/
theorem polynomial_orbit_chart [CompleteSpace F]
    (B : U →L[ℂ] U →L[ℂ] F)
    (solution : U → Prop) [MulAction Q (Subtype solution)] [ProperSMul Q (Subtype solution)]
    (act : W × U → U)
    (eqn : ∀ᶠ y in 𝓝 (0 : U), solution y ↔ D.residual y + B y y = 0)
    (invariant : ∀ᶠ p in 𝓝 (0 : W × U), solution (act p) ↔ solution p.2)
    (identity : ∀ y, act (0,y) = y)
    (smooth : ContDiffAt ℂ 2 act 0)
    (actionD : HasFDerivAt act (D.gauge.coprod (ContinuousLinearMap.id ℂ U)) 0)
    (groupChart : OpenPartialHomeomorph Q W) (hone : (1 : Q) ∈ groupChart.source)
    (hzero : groupChart 1 = 0)
    (compat : ∀ a ∈ groupChart.target, ∀ z : Subtype solution,
      (groupChart.symm a • z : Subtype solution).val = act (a,z.val))
    (hsol : solution 0) (hfree : ∀ g : Q, g • (⟨0,hsol⟩ : Subtype solution) = ⟨0,hsol⟩ → g = 1) :
    ∃ c : OpenPartialHomeomorph (MulAction.orbitRel.Quotient Q (Subtype solution)) D.Harmonic,
      0 ∈ c.target ∧ c.symm 0 = orbitMk (G := Q) (⟨0,hsol⟩ : Subtype solution) ∧
      (∃ σ : D.Harmonic → U, σ 0 = 0 ∧ ContDiffAt ℂ 2 σ 0 ∧
        HasFDerivAt σ D.harmonicInclusion 0 ∧
        ∀ u ∈ c.target, ∃ hu : solution (σ u), c.symm u = orbitMk (G := Q) ⟨σ u,hu⟩) ∧
      ∃ p : U → D.Harmonic, ContDiffAt ℂ 2 p 0 ∧
        ∀ᶠ z : Subtype solution in 𝓝 ⟨0,hsol⟩, c (orbitMk (G := Q) z) = p z.val := by
  obtain ⟨P⟩ := polynomial_solution_product D B solution act eqn invariant identity smooth actionD
  obtain ⟨S,A,hS,h₀,hA,_,hs,e,he,hp⟩ :=
    P.exists_regular_orbit_chart hsol groupChart hone hzero identity compat hfree
  obtain ⟨c,hct,_,hc,hc'⟩ := chart_of_open_homeo hS hA ⟨0,h₀⟩ e
  have hh (u : S) : c.symm u.val = orbitMk (G := Q) ⟨P.sectionMap u.val,hs u u.property⟩ :=
    (hc u).trans (he u)
  refine ⟨c,hct ▸ h₀,?_,⟨P.sectionMap,P.section_at,P.section_smooth,P.section_derivative,?_⟩,
    fun z => (P.coordinates z).2,P.coordinates_smooth.snd,?_⟩
  · apply (hh ⟨0,h₀⟩).trans
    apply congrArg (orbitMk (G := Q))
    exact Subtype.ext P.section_at
  · intro u hu
    rw [hct] at hu
    exact ⟨hs u hu,hh ⟨u,hu⟩⟩
  · filter_upwards [hp] with z hz
    obtain ⟨ha,heq⟩ := hz
    exact (hc' ⟨_,ha⟩).trans heq

end ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl
end
