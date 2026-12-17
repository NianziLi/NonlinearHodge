import ComplexFiberBundle.Geometry.AssociatedBundles.AssociatedTransitionJets

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff Classical
open NzLean.HolomorphicConnections.ReductionCharts
open NzLean.ComplexGeometry.SmoothEffectiveConnectionLifting
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
namespace NzLean.ComplexGeometry.Corollary236
universe u w

section Bundles

variable {S E V G X : Type u} {ι : Type w} [TopologicalSpace S]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [ChartedSpace E S]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace V G]
  [TopologicalSpace X] {U : Domains S ι}
  (P : Principal U E V G X) (F Y : Type u)
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [MulAction G Y]

def frameGerm (i j : ι) (s : S) : E → G :=
  gauge P.atlas i j ∘ (chartAt E s).symm

/-- Principal complex connections on P/N in the induced section atlas.
Smoothness of the finite-dimensional quotient-valued form is tested after
linear maps into V, including the linear representative constructed above.
The gauge equation uses every local lift of the quotient transition. -/
structure Effective where
  coeff : ι → S → E →ₗ[ℂ] EffLie V G F Y
  off : ∀ i s, s ∉ U.dom i → coeff i s = 0
  smooth : ∀ i (b : E → S) x, Test b x → b x ∈ U.dom i → ∀ v : E,
    ∀ L : EffLie V G F Y →ₗ[ℂ] V,
      ContDiffAt ℝ ∞ (fun z => L (coeff i (b z) (velocity b z v))) x
  gaugeLaw : ∀ i j s, s ∈ U.dom i → s ∈ U.dom j → ∀ k : E → G,
    HolAt V k (chartAt E s s) →
    (∀ᶠ z in 𝓝 (chartAt E s s), (frameGerm P i j s z)⁻¹ * k z ∈ ineffective G Y) →
    ∀ (v : E) (a : V), projectLie V G F Y a = coeff i s v →
      coeff j s v = projectLie V G F Y (jet V k (chartAt E s s) (v,a))

/-- Smooth pure (1,0) horizontal splittings on P ×_G Y, holomorphic in
the fiber variable. The graph of coeff is the splitting. The overlap
equation is the differentiated associated-bundle transition with its
vertical component expressed in the j frame. -/
structure Relative where
  coeff : ι → S → E →ₗ[ℂ] (Y → F)
  off : ∀ i s, s ∉ U.dom i → coeff i s = 0
  smooth : ∀ i (b : E → S) x, Test b x → b x ∈ U.dom i → ∀ (v : E) (y : Y),
    ContDiffAt ℝ ∞ (fun z : E × F =>
      fieldIn F y (coeff i (b z.1) (velocity b z.1 v)) z.2) (x,chartAt F y y)
  hol : ∀ i s v, coeff i s v ∈ holSections F Y
  compatible : ∀ i j s, s ∈ U.dom i → s ∈ U.dom j → ∀ (v : E) (y : Y),
    coeff j s v y = back F (gauge P.atlas i j s) y
      (coeff i s v (gauge P.atlas i j s • y)) -
      motion F (frameGerm P i j s) (chartAt E s s) y v

/-- The translation space A^(1,0)(S,n_P) in the principal frames. -/
abbrev KernelForms := {a : Forms U E V //
  (∀ i j s, s ∈ U.dom i → s ∈ U.dom j → ∀ v,
    a.coeff j s v = adj V (gauge P.atlas i j s) (a.coeff i s v)) ∧
  ∀ i s v, a.coeff i s v ∈ LinearMap.ker (tauZero V G F Y)}

variable {P F Y}

theorem Effective.standard (B : Effective P F Y) (i j : ι) (s : S)
    (hi : s ∈ U.dom i) (hj : s ∈ U.dom j) (v : E) (a : V)
    (ha : projectLie V G F Y a = B.coeff i s v) :
    B.coeff j s v = projectLie V G F Y (P.turn i j s (v,a)) := by
  apply B.gaugeLaw i j s hi hj (frameGerm P i j s) (P.hol i j s hi hj) _ v a ha
  exact Eventually.of_forall fun z => by
    rw [inv_mul_cancel]
    exact (ineffective G Y).one_mem

theorem effective_ext {A B : Effective P F Y}
    (h : ∀ i s, s ∈ U.dom i → ∀ v, A.coeff i s v = B.coeff i s v) : A = B := by
  have e : A.coeff = B.coeff := by
    funext i s
    by_cases hs : s ∈ U.dom i
    · exact LinearMap.ext (h i s hs)
    · rw [A.off i s hs, B.off i s hs]
  cases A with
  | mk a ao asmooth ag =>
    cases B with
    | mk b bo bsmooth bg =>
      change a = b at e
      cases e
      rfl

theorem relative_ext {A B : Relative P F Y}
    (h : ∀ i s v, A.coeff i s v = B.coeff i s v) : A = B := by
  have e : A.coeff = B.coeff := by
    funext i s
    exact LinearMap.ext (h i s)
  cases A with
  | mk a ao asmooth ah ag =>
    cases B with
    | mk b bo bsmooth bh bg =>
      change a = b at e
      cases e
      rfl

theorem Relative.evaluation (D : Relative P F Y) (i : ι) (b : E → S)
    (x : E) (hb : Test b x) (hi : b x ∈ U.dom i) (v : E) (y : Y) :
    ContDiffAt ℝ ∞ (fun z => D.coeff i (b z) (velocity b z v) y) x := by
  have hc : ContDiffAt ℝ ∞ (fun z : E => (z,chartAt F y y)) x :=
    contDiff_id.contDiffAt.prodMk contDiffAt_const
  apply ((D.smooth i b x hb hi v y).comp x hc).congr_of_eventuallyEq
  exact Eventually.of_forall fun z =>
    (fieldIn_center F y (D.coeff i (b z) (velocity b z v))).symm

theorem turn_action (h : ActionHol V G F Y) (i j : ι) (s : S)
    (hi : s ∈ U.dom i) (hj : s ∈ U.dom j) (v : E) (a : V) (y : Y) :
    rho V G F y (P.turn i j s (v,a)) =
      motion F (frameGerm P i j s) (chartAt E s s) y v +
      back F (gauge P.atlas i j s) y (rho V G F (gauge P.atlas i j s • y) a) := by
  have he : frameGerm P i j s (chartAt E s s) = gauge P.atlas i j s :=
    congrArg (gauge P.atlas i j) ((chartAt E s).left_inv (mem_chart_source E s))
  rw [← he]
  exact jet_action h P.lie (P.hol i j s hi hj) v a y

/-- Translation by an adjoint form with values in the ineffective ideal. -/
def translate (A : Connection P) (ν : KernelForms P F Y) : Connection P where
  a := A.a.plus ν.1
  compatible i j s hi hj v := by
    change A.a.coeff j s v + ν.1.coeff j s v =
      P.turn i j s (v,A.a.coeff i s v + ν.1.coeff i s v)
    have e : (v,A.a.coeff i s v + ν.1.coeff i s v) =
        (v,A.a.coeff i s v) + ((0 : E),ν.1.coeff i s v) := by simp
    rw [A.compatible i j s hi hj, ν.2.1 i j s hi hj, e, map_add,
      P.turn_vertical i j s hi hj]

variable [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
  [IsScalarTower ℝ ℂ F]

/-- Passing to the effective principal connection. -/
def descend (h : ActionHol V G F Y) (A : Connection P) : Effective P F Y where
  coeff i s := (projectLie V G F Y).comp (A.a.coeff i s)
  off i s hs := by
    apply LinearMap.ext
    intro v
    change projectLie V G F Y (A.a.coeff i s v) = 0
    rw [A.a.off i s hs]
    simp
  smooth i b x hb hi v L :=
    real_post (L.comp (projectLie V G F Y)) (A.a.smooth i b x hb hi v)
  gaugeLaw i j s hi hj k hk hn v a ha := by
    change projectLie V G F Y (A.a.coeff j s v) = _
    rw [A.compatible i j s hi hj]
    exact quotient_jet h P.lie (P.hol i j s hi hj) hk hn v ha.symm

/-- The relative connection induced from effective principal forms. -/
def associate (h : ActionHol V G F Y) (B : Effective P F Y) : Relative P F Y where
  coeff i s := (negativeAction V G F Y).comp (B.coeff i s)
  off i s hs := by
    apply LinearMap.ext
    intro v
    change negativeAction V G F Y (B.coeff i s v) = 0
    rw [B.off i s hs]
    simp
  smooth i b x hb hi v y := by
    have ha := (B.smooth i b x hb hi v (linearLift V G F Y)).neg
    apply (orbit_smooth h y ha).congr_of_eventuallyEq
    filter_upwards with p
    exact congrArg (fun Z : Y → F => fieldIn F y Z p.2)
      (negativeAction_lift V G F Y (B.coeff i (b p.1) (velocity b p.1 v)))
  hol i s v := by
    change negativeAction V G F Y (B.coeff i s v) ∈ holSections F Y
    rw [negativeAction_lift]
    exact tauZero_hol h _
  compatible i j s hi hj v y := by
    let a := linearLift V G F Y (B.coeff i s v)
    have ha : projectLie V G F Y a = B.coeff i s v := project_linearLift V G F Y _
    have hg := B.standard i j s hi hj v a ha
    have he : includeLie V G F Y (B.coeff i s v) = tauZero V G F Y a :=
      (congrArg (includeLie V G F Y) ha.symm).trans (includeLie_project V G F Y a)
    change -(includeLie V G F Y (B.coeff j s v) y) =
      back F (gauge P.atlas i j s) y
        (-(includeLie V G F Y (B.coeff i s v) (gauge P.atlas i j s • y))) -
      motion F (frameGerm P i j s) (chartAt E s s) y v
    rw [hg, includeLie_project, he]
    change -(rho V G F y (P.turn i j s (v,a))) =
      back F (gauge P.atlas i j s) y (-(rho V G F (gauge P.atlas i j s • y) a)) -
      motion F (frameGerm P i j s) (chartAt E s s) y v
    rw [turn_action h (P := P) i j s hi hj, map_neg]
    abel

def induced (h : ActionHol V G F Y) (A : Connection P) : Relative P F Y :=
  associate h (descend h A)

/-- The graph is the differential of the local quotient map applied to
the principal horizontal vector. This also fixes the sign convention. -/
theorem induced_graph (h : ActionHol V G F Y) (A : Connection P) (i : ι)
    (s : S) (v : E) (y : Y) :
    (v,(induced h A).coeff i s v y) = (v,-rho V G F y (A.a.coeff i s v)) ∧
    (v,(induced h A).coeff i s v y) =
      fderiv ℂ (fun z : E × V => (z.1,orbitIn V G F y y z.2))
        (chartAt E s s,chartAt V (1 : G) 1) (v,-A.a.coeff i s v) := by
  let p := (chartAt E s s,chartAt V (1 : G) 1)
  let pr₁ := ContinuousLinearMap.fst ℂ E V
  let pr₂ := ContinuousLinearMap.snd ℂ E V
  have df : HasFDerivAt (⇑pr₁) pr₁ p := pr₁.hasFDerivAt
  have ds : HasFDerivAt (⇑pr₂) pr₂ p := pr₂.hasFDerivAt
  have ho : HasFDerivAt (orbitIn V G F y y) (rho V G F y) (pr₂ p) :=
    (orbit_diff h y y (mem_chart_source F y)).hasFDerivAt
  have dc := ho.comp p ds
  have dp := df.prodMk dc
  have d : HasFDerivAt (fun z : E × V => (z.1,orbitIn V G F y y z.2))
      ((ContinuousLinearMap.fst ℂ E V).prod
        ((rho V G F y).comp (ContinuousLinearMap.snd ℂ E V))) p := dp
  have e : (v,(induced h A).coeff i s v y) = (v,-rho V G F y (A.a.coeff i s v)) := by
    change (v,-(includeLie V G F Y (projectLie V G F Y (A.a.coeff i s v)) y)) = _
    rw [includeLie_project] <;> rfl
  refine ⟨e,?_⟩
  rw [e, d.fderiv]
  change (v,-rho V G F y (A.a.coeff i s v)) = (v,rho V G F y (-A.a.coeff i s v))
  rw [map_neg]

theorem associate_injective (h : ActionHol V G F Y) :
    Function.Injective (associate (P := P) h) := by
  intro A B e
  apply effective_ext
  intro i s _ v
  apply negativeAction_injective V G F Y
  exact congrArg (fun D : Relative P F Y => D.coeff i s v) e

theorem descend_translate (h : ActionHol V G F Y) (A : Connection P)
    (ν : KernelForms P F Y) : descend h (translate A ν) = descend h A := by
  apply effective_ext
  intro i s _ v
  have hn : projectLie V G F Y (ν.1.coeff i s v) = 0 := by
    apply includeLie_injective V G F Y
    rw [includeLie_project, map_zero]
    exact ν.2.2 i s v
  change projectLie V G F Y (A.a.coeff i s v + ν.1.coeff i s v) =
    projectLie V G F Y (A.a.coeff i s v)
  rw [map_add, hn, add_zero]

/-- The fibers of the projection are precisely the translations by
smooth forms with values in n_P. -/
theorem descent_fiber (h : ActionHol V G F Y) (A B : Connection P) :
    descend h A = descend h B ↔ ∃! ν : KernelForms P F Y, B = translate A ν := by
  constructor
  · intro he
    let a := B.a.minus A.a
    have hc : ∀ i j s, s ∈ U.dom i → s ∈ U.dom j → ∀ v,
        a.coeff j s v = adj V (gauge P.atlas i j s) (a.coeff i s v) := by
      intro i j s hi hj v
      change B.a.coeff j s v - A.a.coeff j s v =
        adj V (gauge P.atlas i j s) (B.a.coeff i s v - A.a.coeff i s v)
      rw [B.compatible i j s hi hj, A.compatible i j s hi hj,
        P.turn_formula i j s hi hj, P.turn_formula i j s hi hj, map_sub]
      abel
    have hn : ∀ i s v, a.coeff i s v ∈ LinearMap.ker (tauZero V G F Y) := by
      intro i s v
      have e := congrArg (fun D : Effective P F Y => includeLie V G F Y (D.coeff i s v)) he
      change includeLie V G F Y (projectLie V G F Y (A.a.coeff i s v)) =
        includeLie V G F Y (projectLie V G F Y (B.a.coeff i s v)) at e
      rw [includeLie_project, includeLie_project] at e
      change tauZero V G F Y (B.a.coeff i s v - A.a.coeff i s v) = 0
      rw [map_sub, e, sub_self]
    let ν : KernelForms P F Y := ⟨a,hc,hn⟩
    refine ⟨ν,?_,?_⟩
    · apply Connection.ext_on
      intro i s _ v
      change B.a.coeff i s v = A.a.coeff i s v + (B.a.coeff i s v - A.a.coeff i s v)
      abel
    · intro μ hμ
      apply Subtype.ext
      apply Forms.ext_on
      intro i s _ v
      have e := congrArg (fun C : Connection P => C.a.coeff i s v) hμ
      change B.a.coeff i s v = A.a.coeff i s v + μ.1.coeff i s v at e
      change μ.1.coeff i s v = B.a.coeff i s v - A.a.coeff i s v
      rw [e]
      abel
  · rintro ⟨ν,rfl,_⟩
    exact (descend_translate h A ν).symm

end Bundles
end NzLean.ComplexGeometry.Corollary236
end
