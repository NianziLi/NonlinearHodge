import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyOrbitDerivative

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

set_option maxHeartbeats 2400000

variable {P E S G ι κ η Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {A : Atlas P E S G ι} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}

/-- Differentiate a left inverse to a product chart along a vector whose
first component vanishes. -/
private theorem split_vertical {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {b : E → M} {a : E → Z} {F : M × Z → E} {x : E}
    (db : DifferentiableAt ℝ b x) (da : DifferentiableAt ℝ a x)
    (dF : DifferentiableAt ℝ F (b x,a x))
    (hinv : ∀ᶠ y in 𝓝 x, F (b y,a y) = y)
    (u : E) (hu : fderiv ℝ b x u = 0) :
    ∃ w : Z, u = fderiv ℝ (fun t => F (b x,t)) (a x) w := by
  have h₁ := dF.hasFDerivAt.comp (f := fun y => (b y,a y)) x
    (db.hasFDerivAt.prodMk da.hasFDerivAt)
  have h₂ := dF.hasFDerivAt.comp (f := fun t => (b x,t)) (a x)
    ((hasFDerivAt_const (𝕜 := ℝ) (x := a x) (c := b x)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (a x)))
  have hi : (fun y => F (b y,a y)) =ᶠ[𝓝 x] id := hinv
  have hv := congrArg (fun L : E →L[ℝ] E => L u) (h₁.unique
    ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq hi))
  refine ⟨fderiv ℝ a x u,?_⟩
  rw [show fderiv ℝ (fun t => F (b x,t)) (a x) = _ from h₂.fderiv]
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    zero_apply,ContinuousLinearMap.id_apply,hu] using hv.symm

/-- Continuity of a fixed left translation follows already from the
principal action and the inverse product chart over a single point. -/
private theorem left_continuous (pr : Principal A D H) {s : S} (C : PrincipalPatch A D H s)
    (g t : G) : ContinuousAt (fun u => g * u) t := by
  let p := A.R g (C.σ s)
  have hv : A.π (A.R t p) ∈ C.V := by
    have h : A.R t p = A.R (g*t) (C.σ s) := pr.act g t _
    rw [h,← (A.fibers (C.σ s) _).mpr ⟨g*t,rfl⟩,C.projects s C.mem]
    exact C.mem
  have he : (fun u => g * u) = C.ρ ∘ (fun u => A.R u p) := by
    funext u
    change g * u = C.ρ (A.R u (A.R g (C.σ s)))
    rw [pr.act,C.inverse s C.mem]
  rw [he]
  have cr : ContinuousAt (fun u => A.R u p) t :=
    pr.joint.continuousAt.comp (f := fun u => (u,p)) (continuousAt_id.prodMk_nhds continuousAt_const)
  exact (C.contGroup.continuousAt ((C.op.preimage A.cπ).mem_nhds hv)).comp (f := fun u => A.R u p) cr

private theorem left_chart_diff (hc : ComplexSemisimple H e) {j l : η} {g t : G}
    (ht : t ∈ (H.c j).source) (hl : g * t ∈ (H.c l).source) :
    DifferentiableAt ℝ (fun v => H.c l (g * (H.c j).symm v)) (H.c j t) := by
  obtain ⟨k,hk⟩ := H.cover g
  have hm := hc.mult k j l (H.c k g) (H.c j t)
    ((H.c k).map_source hk) ((H.c j).map_source ht) (by rwa [(H.c k).left_inv hk,(H.c j).left_inv ht])
  have hd := (hm.restrictScalars ℝ).comp (f := fun z : Z => (H.c k g,z)) (H.c j t)
    ((differentiableAt_const _).prodMk differentiableAt_id)
  simpa only [Function.comp_def,(H.c k).left_inv hk] using hd

/-- Recenter the inverse product chart at the group identity. -/
private theorem centered_coordinate_diff (hc : ComplexSemisimple H e)
    {p : P} {i : ι} (hi : p ∈ (A.c i).source) (C : PrincipalPatch A D H (A.π p)) :
    DifferentiableAt ℝ
      (fun y => H.c e ((C.ρ p)⁻¹ * C.ρ ((A.c i).symm y))) (A.c i p) := by
  obtain ⟨j,hj⟩ := H.cover (C.ρ p)
  have hd := (C.coSmooth i j (A.c i p) ((A.c i).map_source hi)
    (by rw [(A.c i).left_inv hi]; exact C.mem)
    (by rwa [(A.c i).left_inv hi])).differentiableAt (by simp)
  have hm := left_chart_diff hc (g := (C.ρ p)⁻¹) (l := e) hj
    (by rw [inv_mul_cancel]; exact hc.identityChart)
  have hq : C.ρ ((A.c i).symm (A.c i p)) = C.ρ p := by rw [(A.c i).left_inv hi]
  rw [← congrArg (H.c j) hq] at hm
  apply (hm.comp (f := fun y => H.c j (C.ρ ((A.c i).symm y))) (A.c i p) hd).congr_of_eventuallyEq
  have cr : ContinuousAt (fun y => C.ρ ((A.c i).symm y)) (A.c i p) := by
    have c : ContinuousAt C.ρ ((A.c i).symm (A.c i p)) := by
      rw [(A.c i).left_inv hi]
      exact C.contGroup.continuousAt ((C.op.preimage A.cπ).mem_nhds C.mem)
    exact c.comp ((A.c i).symm.continuousAt ((A.c i).map_source hi))
  filter_upwards [cr.eventually ((H.c j).open_source.eventually_mem (by simpa only [hq] using hj))] with y hy
  simp only [Function.comp_apply,(H.c j).left_inv hy]

/-- The recentered local trivialization sends the identity of the group to p. -/
private theorem centered_product_diff (pr : Principal A D H) (hc : ComplexSemisimple H e)
    {p : P} {i : ι} {l : κ} (hi : p ∈ (A.c i).source)
    (hl : A.π p ∈ (D.c l).source) (C : PrincipalPatch A D H (A.π p)) :
    DifferentiableAt ℝ (fun q : (Fin 2 → ℝ) × Z =>
      A.c i (A.R (C.ρ p * (H.c e).symm q.2) (C.σ ((D.c l).symm q.1))))
      (D.c l (A.π p),H.c e 1) := by
  obtain ⟨j,hj⟩ := H.cover (C.ρ p)
  have he := hc.identityChart
  let w := (D.c l (A.π p),H.c e 1)
  let L := fun v => H.c j (C.ρ p * (H.c e).symm v)
  have hd : DifferentiableAt ℝ L (H.c e 1) :=
    left_chart_diff hc he (by rwa [mul_one])
  have hq : L (H.c e 1) = H.c j (C.ρ p) := by
    simp only [L,(H.c e).left_inv he,mul_one]
  have hu := (C.smooth l j i (D.c l (A.π p)) (H.c j (C.ρ p))
    ((D.c l).map_source hl) ((H.c j).map_source hj)
    (by rw [(D.c l).left_inv hl]; exact C.mem)
    (by rwa [(D.c l).left_inv hl,(H.c j).left_inv hj,C.trivial p C.mem])).differentiableAt (by simp)
  rw [← hq] at hu
  have hm : DifferentiableAt ℝ (fun q : (Fin 2 → ℝ) × Z => (q.1,L q.2)) w :=
    differentiableAt_fst.prodMk (hd.comp (f := Prod.snd) w differentiableAt_snd)
  apply (hu.comp (f := fun q => (q.1,L q.2)) w hm).congr_of_eventuallyEq
  have cr : ContinuousAt (fun q : (Fin 2 → ℝ) × Z => C.ρ p * (H.c e).symm q.2) w :=
    (left_continuous pr C _ _).comp
      (((H.c e).symm.continuousAt ((H.c e).map_source he)).comp (x := w) continuousAt_snd)
  have hw : C.ρ p * (H.c e).symm w.2 ∈ (H.c j).source := by
    simpa only [w,(H.c e).left_inv he,mul_one] using hj
  filter_upwards [cr.eventually ((H.c j).open_source.eventually_mem hw)] with q hq'
  simp only [Function.comp_apply,L,(H.c j).left_inv hq']

/-- The kernel of the differential of the principal projection is
precisely the image of the differential of the orbit through p. -/
theorem vertical_iff_infinitesimal (pr : Principal A D H) (hc : ComplexSemisimple H e)
    {p : P} {i : ι} {l : κ} (hi : p ∈ (A.c i).source)
    (hl : A.π p ∈ (D.c l).source) (u : E) :
    fderiv ℝ ((D.c l) ∘ A.π ∘ (A.c i).symm) (A.c i p) u = 0 ↔
      ∃ w : Z, u = infinitesimal A H e i p w := by
  obtain ⟨C⟩ := pr.patches (A.π p)
  let x := A.c i p
  let b := (D.c l) ∘ A.π ∘ (A.c i).symm
  let a := fun y => H.c e ((C.ρ p)⁻¹ * C.ρ ((A.c i).symm y))
  let F := fun q : (Fin 2 → ℝ) × Z =>
    A.c i (A.R (C.ρ p * (H.c e).symm q.2) (C.σ ((D.c l).symm q.1)))
  let R := fun t => A.c i (A.R ((H.c e).symm t) p)
  have hx := (A.c i).map_source hi
  have hπ : b x = D.c l (A.π p) := by
    simp only [x,b,Function.comp_apply,(A.c i).left_inv hi]
  have hρ : a x = H.c e 1 := by
    simp only [x,a,(A.c i).left_inv hi,inv_mul_cancel]
  have db : DifferentiableAt ℝ b x := (pr.projection i l x hx
    (by change A.π ((A.c i).symm (A.c i p)) ∈ _; rwa [(A.c i).left_inv hi])).differentiableAt (by simp)
  have dF : DifferentiableAt ℝ F (b x,a x) := by
    rw [hπ,hρ]
    exact centered_product_diff pr hc hi hl C
  have hR : (fun t => F (b x,t)) = R := by
    funext t
    simp only [F,hπ,R,(D.c l).left_inv hl,← pr.act,C.trivial p C.mem]
  constructor
  · intro hu
    have da : DifferentiableAt ℝ a x := centered_coordinate_diff hc hi C
    have hinv : ∀ᶠ y in 𝓝 x, F (b y,a y) = y := by
      have ct : ContinuousAt (A.c i).symm x := (A.c i).symm.continuousAt hx
      have cp : ContinuousAt (A.π ∘ (A.c i).symm) x := A.cπ.continuousAt.comp ct
      have hp : (A.π ∘ (A.c i).symm) x = A.π p := by
        simp only [x,Function.comp_apply,(A.c i).left_inv hi]
      have hmem : (A.π ∘ (A.c i).symm) x ∈ C.V := by rw [hp]; exact C.mem
      have cm : ContinuousAt (C.ρ ∘ (A.c i).symm) x :=
        (C.contGroup.continuousAt ((C.op.preimage A.cπ).mem_nhds hmem)).comp ct
      have ca : ContinuousAt (fun y => (C.ρ p)⁻¹ * C.ρ ((A.c i).symm y)) x :=
        (left_continuous pr C _ _).comp (f := C.ρ ∘ (A.c i).symm) cm
      have hm : (C.ρ p)⁻¹ * C.ρ ((A.c i).symm x) ∈ (H.c e).source := by
        rw [show (A.c i).symm x = p from (A.c i).left_inv hi,inv_mul_cancel]
        exact hc.identityChart
      filter_upwards [(A.c i).open_target.eventually_mem hx,
        cp.eventually (C.op.eventually_mem hmem),
        cp.eventually ((D.c l).open_source.eventually_mem (by rwa [hp])),
        ca.eventually ((H.c e).open_source.eventually_mem hm)] with y hy hy' hy₁ hy₂
      change A.π ((A.c i).symm y) ∈ C.V at hy'
      change A.π ((A.c i).symm y) ∈ (D.c l).source at hy₁
      simp only [F,b,a,Function.comp_apply,(D.c l).left_inv hy₁,(H.c e).left_inv hy₂,
        mul_inv_cancel_left,C.trivial _ hy',(A.c i).right_inv hy]
    have res := split_vertical db da dF hinv u hu
    rw [hR,hρ] at res
    exact res
  · rintro ⟨w,rfl⟩
    have dr : DifferentiableAt ℝ R (H.c e 1) := by
      rw [← hR,← hρ]
      exact dF.comp (f := fun t => (b x,t)) (a x)
        ((differentiableAt_const _).prodMk differentiableAt_id)
    have hr : R (H.c e 1) = x := by
      simp only [R,x,(H.c e).left_inv hc.identityChart,pr.unit]
    have c : ContinuousAt (fun t => A.R ((H.c e).symm t) p) (H.c e 1) :=
      pr.joint.continuousAt.comp (f := fun t => ((H.c e).symm t,p))
        (((H.c e).symm.continuousAt ((H.c e).map_source hc.identityChart)).prodMk_nhds
          continuousAt_const)
    have he : (b ∘ R) =ᶠ[𝓝 (H.c e 1)] fun _ => D.c l (A.π p) := by
      filter_upwards [c.eventually ((A.c i).open_source.eventually_mem
        (by simpa only [(H.c e).left_inv hc.identityChart,pr.unit] using hi))] with t ht
      simp only [b,R,Function.comp_apply,(A.c i).left_inv ht]
      exact congrArg (D.c l) ((A.fibers p _).mpr ⟨_,rfl⟩).symm
    have dz : fderiv ℝ (b ∘ R) (H.c e 1) = 0 :=
      he.fderiv_eq.trans (hasFDerivAt_const (D.c l (A.π p)) (H.c e 1)).fderiv
    rw [fderiv_comp _ (by rw [hr]; exact db) dr,hr] at dz
    exact DFunLike.congr_fun dz w

/-- Two local lifts of the same map that meet at the point have
differentials differing by an infinitesimal principal action. -/
theorem lift_difference_vertical (pr : Principal A D H) (hc : ComplexSemisimple H e)
    {i : ι} {z : ℂ} {σ τ : ℂ → P} (he : σ z = τ z) (hi : σ z ∈ (A.c i).source)
    (hs : ContinuousAt σ z) (ht : ContinuousAt τ z)
    (hs' : DifferentiableAt ℝ (A.c i ∘ σ) z) (ht' : DifferentiableAt ℝ (A.c i ∘ τ) z)
    (hproj : A.π ∘ σ =ᶠ[𝓝 z] A.π ∘ τ) (v : ℂ) :
    ∃ w : Z, fderiv ℝ (A.c i ∘ σ) z v - fderiv ℝ (A.c i ∘ τ) z v =
      infinitesimal A H e i (σ z) w := by
  obtain ⟨l,hl⟩ := D.cover (A.π (σ z))
  apply (vertical_iff_infinitesimal pr hc hi hl _).mp
  let b := (D.c l) ∘ A.π ∘ (A.c i).symm
  have ds : DifferentiableAt ℝ b ((A.c i ∘ σ) z) :=
    (pr.projection i l _ ((A.c i).map_source hi)
      (by rwa [(A.c i).left_inv hi])).differentiableAt (by simp)
  have hst : (A.c i ∘ σ) z = (A.c i ∘ τ) z := congrArg (A.c i) he
  have dt : DifferentiableAt ℝ b ((A.c i ∘ τ) z) := hst ▸ ds
  have hh : b ∘ (A.c i ∘ σ) =ᶠ[𝓝 z] b ∘ (A.c i ∘ τ) := by
    filter_upwards [hs.eventually ((A.c i).open_source.eventually_mem hi),
      ht.eventually ((A.c i).open_source.eventually_mem (by rwa [← he])),hproj] with t hs₁ ht₁ ht₂
    simp only [b,Function.comp_apply,(A.c i).left_inv hs₁,(A.c i).left_inv ht₁]
    exact congrArg (D.c l) ht₂
  have hd := hh.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ds hs',fderiv_comp _ dt ht',← hst] at hd
  rw [map_sub,sub_eq_zero]
  exact DFunLike.congr_fun hd v

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
