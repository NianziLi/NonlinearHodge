import ComplexFiberBundle.Geometry.HodgeVariation.CommonCurveCoordinates
import ComplexFiberBundle.Geometry.FlatBundles.FlatHorizontalAtlas

noncomputable section
open Set Filter
open scoped Topology unitInterval
open NonlinearHodge.PaperGeometry.FlatCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.GermContinuation

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G X : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace X] {L : LieCharts G}
  (a : Connection L X) {x y z : X}

/-- In the chart centered at i, the section through the identity is
y ↦ a i y in the pointwise frames of the given flat connection. -/
def patch (i : X) : Set X := interior {y | ∀ᶠ z in 𝓝 y,
    a.val y z * a.val i y = a.val i z}

omit [IsTopologicalGroup G] in
theorem patch_mem (i : X) : i ∈ patch a i :=
  mem_interior_iff_mem_nhds.mpr (a.property.2.1 i)

omit [IsTopologicalGroup G] in
theorem patch_next {i y : X} (h : y ∈ patch a i) :
    ∀ᶠ z in 𝓝 y, a.val y z * a.val i y = a.val i z := by
  unfold patch at h
  have he := interior_subset h
  exact he

def ratio (i j y : X) := (a.val j y)⁻¹ * a.val i y

omit [IsTopologicalGroup G] in
theorem fixed_ratio (i j y : X) (h : y ∈ patch a i ∩ patch a j) :
    ∀ᶠ z in 𝓝 y, ratio a i j z = ratio a i j y := by
  have hi : ∀ᶠ z in 𝓝 y, a.val y z * a.val i y = a.val i z := patch_next a h.1
  have hj : ∀ᶠ z in 𝓝 y, a.val y z * a.val j y = a.val j z := patch_next a h.2
  filter_upwards [hi,hj] with z hz hz'
  rw [ratio,ratio,← hz,← hz',mul_inv_rev,mul_assoc,inv_mul_cancel_left]

def core : FiberBundleCore X X G where
  baseSet := patch a
  isOpen_baseSet _ := isOpen_interior
  indexAt := id
  mem_baseSet_at := patch_mem a
  coordChange i j y g := ratio a i j y * g
  coordChange_self i x _ g := by simp [ratio]
  coordChange_comp i j k x _ g := by simp [ratio,mul_assoc]
  continuousOn_coordChange i j := by
    intro p hp
    have h : ContinuousAt (fun u : X × G => ratio a i j u.1 * u.2) p := by
      have h₀ : ContinuousAt (fun u : X × G => ratio a i j p.1 * u.2) p :=
        continuousAt_const.mul continuousAt_snd
      apply h₀.congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.eventually (fixed_ratio a i j p.1 hp.1)] with t ht
      exact congrArg (· * t.2) ht
    exact h.continuousWithinAt

theorem flat : Flat (core a) := by
  intro i j g
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (fixed_ratio a i j y.val y.property)] with z hz
  exact congrArg (· * g) hz

theorem right (i j x : X) (g k : G) :
    (core a).coordChange i j x (g*k) = (core a).coordChange i j x g * k :=
  (mul_assoc _ _ _).symm

abbrev sheets := horizontalCore (core a) (flat a)

abbrev covering : IsCoveringMap (sheets a).proj :=
  horizontal_isCoveringMap (core a) (flat a)

def mark (x : X) (g : G) : (sheets a).proj ⁻¹' {x} :=
  ⟨⟨x,⟨g⟩⟩,rfl⟩

def label {x : X} (e : (sheets a).proj ⁻¹' {x}) : G := e.val.2.point

theorem mark_label {x : X} (e : (sheets a).proj ⁻¹' {x}) :
    mark a x (label a e) = e := by
  rcases e with ⟨⟨v,⟨u⟩⟩,h⟩
  change v = x at h
  subst v
  rfl

/-- Parallel continuation acts on the original pointwise labels. -/
def carry (p : Path.Homotopic.Quotient x y) (g : G) : G :=
  label a ((covering a).monodromy p (mark a x g))

theorem carry_refl (x : X) (g : G) : carry a (.refl x) g = g := by
  rw [carry,(covering a).monodromy_refl]
  rfl

theorem carry_trans (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) (g : G) :
    carry a (p.trans q) g = carry a q (carry a p g) := by
  unfold carry
  rw [(covering a).monodromy_trans_apply,mark_label]

theorem local_label (i y : X) (g : G) :
    ((sheets a).localTriv i (⟨y,⟨g⟩⟩ : (sheets a).TotalSpace)).2 =
      Plaque.mk ((a.val i y)⁻¹ * g) := by
  change Plaque.mk ((a.val i y)⁻¹ * a.val y y * g) = _
  rw [a.property.1,mul_one]

def Follows (p : I → X) (g : I → G) : Prop :=
  ∀ t, ∀ᶠ u in 𝓝 t, g u = a.val (p t) (p u) * g t

theorem follows_iff (p : I → X) (hp : Continuous p) (g : I → G) :
    Follows a p g ↔
    Continuous (fun u => (⟨p u,⟨g u⟩⟩ : (sheets a).TotalSpace)) := by
  let f := fun u => (⟨p u,⟨g u⟩⟩ : (sheets a).TotalSpace)
  let e := fun t => ((sheets a).localTriv (p t)).toOpenPartialHomeomorph
  have hmem (t : I) : f t ∈ (e t).source :=
    (sheets a).mk_mem_localTrivAt_source (p t) ⟨g t⟩
  have he (t u : I) : ((e t) (f u)).2 = Plaque.mk ((a.val (p t) (p u))⁻¹ * g u) :=
    local_label a _ _ _
  rw [continuous_iff_continuousAt]
  constructor
  · intro h t
    have h₁ : ContinuousAt (fun u => ((e t) (f u)).2) t := by
      apply (show ContinuousAt (fun _ : I => Plaque.mk (g t)) t from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [h t] with u hu
      rw [he,hu,inv_mul_cancel_left]
    have he' : f ⁻¹' (e t).source ∈ 𝓝 t :=
      (hp.continuousAt (x := t)) (isOpen_interior.mem_nhds (patch_mem a (p t)))
    exact ((e t).continuousAt_iff_continuousAt_comp_left he').mpr
      (hp.continuousAt.prodMk h₁)
  · intro h t
    have hc : ContinuousAt (fun u => ((e t) (f u)).2) t :=
      (((e t).continuousAt (hmem t)).comp (h t)).snd
    have hv : ∀ᶠ u in 𝓝 t, ((e t) (f u)).2 = ((e t) (f t)).2 :=
      hc (isOpen_discrete _ |>.mem_nhds (mem_singleton (((e t) (f t)).2)))
    filter_upwards [hv] with u hu
    rw [he,he,a.property.1,inv_one,one_mul] at hu
    exact (inv_mul_eq_iff_eq_mul.mp (congrArg Plaque.point hu))

/-- The parallel-transport rule along a path is stated just in terms of
the differential connection germ. In particular the transverse labels
are not required to be continuous in any extraneous topology. -/
theorem carry_iff (p : Path x y) (u v : G) :
    carry a (.mk p) u = v ↔ ∃ g : I → G, g 0 = u ∧ Follows a p g ∧ g 1 = v := by
  let e := mark a x u
  let h : p.toContinuousMap 0 = (sheets a).proj e.val := p.source
  let F := (covering a).liftPath p.toContinuousMap e.val h
  constructor
  · intro hv
    let g : I → G := fun t => (F t).2.point
    have hf (t : I) : (F t).1 = p t := congrFun ((covering a).liftPath_lifts _ _ h) t
    refine ⟨g,?_,(follows_iff a p p.continuous g).mpr ?_,?_⟩
    · exact congrArg (fun w : (sheets a).TotalSpace => w.2.point)
        ((covering a).liftPath_zero p.toContinuousMap e.val h)
    · have he : (fun t => (⟨p t,⟨g t⟩⟩ : (sheets a).TotalSpace)) = F := by
        funext t
        rw [← hf t]
        rfl
      rw [he]
      exact F.continuous
    · exact hv
  · rintro ⟨g,h₀,hg,h₁⟩
    let Γ : C(I,(sheets a).TotalSpace) := ⟨_,(follows_iff a p p.continuous g).mp hg⟩
    have hΓ : Γ 0 = e.val := by
      change (⟨p 0,⟨g 0⟩⟩ : (sheets a).TotalSpace) = ⟨x,⟨u⟩⟩
      rw [p.source,h₀]
    have he := (covering a).monodromy_eq_apply_one (γ := p) (Γ := Γ) (e := e) rfl hΓ
    exact (congrArg (fun w : (sheets a).TotalSpace => w.2.point) he).trans h₁

def transport (p : Path.Homotopic.Quotient x y) : G := carry a p 1

theorem carry_mul (p : Path.Homotopic.Quotient x y) (u : G) :
    carry a p u = transport a p * u := by
  obtain ⟨p⟩ := p
  obtain ⟨g,h₀,hg,h₁⟩ := (carry_iff a p 1 (transport a (.mk p))).mp rfl
  apply (carry_iff a p u _).mpr
  refine ⟨fun t => g t * u,by simp only [h₀,one_mul],?_,congrArg (· * u) h₁⟩
  intro t
  filter_upwards [hg t] with s hs
  rw [hs,mul_assoc]

theorem transport_refl (x : X) : transport a (.refl x) = 1 := carry_refl a x 1

theorem transport_trans (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) :
    transport a (p.trans q) = transport a q * transport a p :=
  (carry_trans a p q 1).trans (carry_mul a q _)

theorem transport_inv (p : Path.Homotopic.Quotient x y) :
    transport a p.symm = (transport a p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← transport_trans,Path.Homotopic.Quotient.trans_symm,transport_refl]

def representation (x : X) : FundamentalGroup X x →* G where
  toFun p := transport a p.asHom
  map_one' := transport_refl a x
  map_mul' p q := transport_trans a q.asHom p.asHom

theorem carry_gauge {b : Connection L X} (k : X → G)
    (hk : ∀ x, ∀ᶠ y in 𝓝 x, k y * a.val x y = b.val x y * k x)
    (p : Path.Homotopic.Quotient x y) :
    transport b p * k x = k y * transport a p := by
  obtain ⟨p⟩ := p
  change transport b (.mk p) * k x = k y * transport a (.mk p)
  rw [← carry_mul]
  obtain ⟨g,h₀,hg,h₁⟩ := (carry_iff a p 1 (transport a (.mk p))).mp rfl
  apply (carry_iff b p _ _).mpr
  refine ⟨fun t => k (p t) * g t,by simp only [p.source,h₀,mul_one],?_,by simp only [p.target,h₁]⟩
  intro t
  filter_upwards [hg t,p.continuous.continuousAt.eventually (hk (p t))] with s hs h
  rw [hs,← mul_assoc,h,mul_assoc]

/-- Recover the germ from all paths staying in the horizontal chart. -/
theorem transport_patch (p : Path x y) (hp : ∀ t, p t ∈ patch a x) :
    transport a (.mk p) = a.val x y := by
  apply (carry_iff a p 1 _).mpr
  refine ⟨fun t => a.val x (p t),by simp only [p.source,a.property.1],?_,
    by simp only [p.target]⟩
  intro t
  filter_upwards [p.continuous.continuousAt.eventually (patch_next a (hp t))] with u hu
  exact hu.symm

variable [LocallyPathConnectedSpace X]

theorem local_path (b : Connection L X) (x : X) :
    ∀ᶠ y in 𝓝 x, ∃ p : Path.Homotopic.Quotient x y,
      transport a p = a.val x y ∧ transport b p = b.val x y := by
  obtain ⟨U,⟨hu,hc⟩,hs⟩ := (path_connected_basis x).mem_iff.mp
    (inter_mem (isOpen_interior.mem_nhds (patch_mem a x))
      (isOpen_interior.mem_nhds (patch_mem b x)))
  filter_upwards [hu] with y hy
  obtain ⟨p,hp⟩ := hc.joinedIn x (mem_of_mem_nhds hu) y hy
  exact ⟨.mk p,transport_patch a p (fun t => (hs (hp t)).1),
    transport_patch b p (fun t => (hs (hp t)).2)⟩

variable [PathConnectedSpace X]

def conjugate {s : X} (ρ τ : FundamentalGroup X s →* G) : Prop :=
  ∃ k : G, ∀ γ, τ γ * k = k * ρ γ

def irreducible (L : LieCharts G) {s : X} (ρ : FundamentalGroup X s →* G) : Prop :=
  ∀ l : ℂ → G, Cocharacter L l → (∃ g : G, ¬ InParabolic l g) →
    ∀ c : G, ¬ ∀ γ, InParabolic l (c⁻¹ * ρ γ * c)

def route (s x : X) : Path.Homotopic.Quotient s x := .mk (PathConnectedSpace.somePath s x)

def loop (s : X) (p : Path.Homotopic.Quotient x y) : FundamentalGroup X s :=
  FundamentalGroup.fromPath (((route s x).trans p).trans (route s y).symm)

omit [LocallyPathConnectedSpace X] in
theorem loop_value (s : X) (p : Path.Homotopic.Quotient x y) :
    representation a s (loop s p) =
      (transport a (route s y))⁻¹ * (transport a p * transport a (route s x)) := by
  change transport a (((route s x).trans p).trans (route s y).symm) = _
  rw [transport_trans,transport_trans,transport_inv]

/-- Containment in a conjugate of a proper parabolic would give a
horizontal reduction. The labels r are expressed in the pointwise
frames, as in the definition of an irreducible connection germ. -/
theorem irreducible_rep (s : X) : irreducible L (representation a s) := by
  intro l hl hp c hc
  let r (x : X) := transport a (route s x) * c
  refine a.property.2.2 l hl hp ⟨r,fun x => ?_⟩
  filter_upwards [local_path a a x] with y hy
  obtain ⟨p,hp,_⟩ := hy
  have h := hc (loop s p)
  rw [loop_value,hp] at h
  simpa only [r,mul_inv_rev,mul_assoc] using h

theorem gauge_iff (b : Connection L X) (s : X) :
    Gauge L X a b ↔ conjugate (representation a s) (representation b s) := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k s,fun γ => carry_gauge a k hk γ.asHom⟩
  · rintro ⟨c,hc⟩
    let u (x : X) := transport b (route s x) * c * (transport a (route s x))⁻¹
    refine ⟨u,fun x => ?_⟩
    filter_upwards [local_path a b x] with y hy
    obtain ⟨p,h₁,h₂⟩ := hy
    have h := hc (loop s p)
    rw [loop_value,loop_value,h₁,h₂] at h
    have hh := congrArg (fun t => transport b (route s y) * t * (transport a (route s x))⁻¹) h.symm
    simpa only [u,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left,mul_inv_cancel,mul_one] using hh

abbrev Reps (L : LieCharts G) (s : X) :=
  {ρ : FundamentalGroup X s →* G // irreducible L ρ}

def orbit (L : LieCharts G) (s : X) : Setoid (Reps L s) where
  r a b := conjugate a.val b.val
  iseqv := by
    constructor
    · intro p
      exact ⟨1,fun γ => by rw [one_mul,mul_one]⟩
    · rintro p q ⟨k,h⟩
      refine ⟨k⁻¹,fun γ => ?_⟩
      rw [mul_inv_eq_iff_eq_mul, mul_assoc,h γ,inv_mul_cancel_left]
    · rintro p q r ⟨k,h⟩ ⟨u,h'⟩
      exact ⟨u*k,fun γ => by rw [← mul_assoc,h' γ,mul_assoc,h γ,mul_assoc]⟩

abbrev Classes (L : LieCharts G) (s : X) := Quotient (orbit L s)

def toBetti (s : X) : Classes L s :=
  Quotient.mk _ ⟨representation a s,irreducible_rep a s⟩

theorem toBetti_eq (b : Connection L X) (s : X) :
    toBetti a s = toBetti b s ↔ Gauge L X a b :=
  Quotient.eq.trans (gauge_iff a b s).symm

def flatClassEmbedding (L : LieCharts G) (s : X) : FlatClass L X ↪ Classes L s where
  toFun := Quot.lift (fun a => toBetti a s) (fun a b h => (toBetti_eq a b s).mpr h)
  inj' := by
    intro q r
    induction q using Quot.inductionOn with
    | h a =>
      induction r using Quot.inductionOn with
      | h b => exact fun e => Quot.sound ((toBetti_eq a b s).mp e)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.GermContinuation

open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

open GermContinuation

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {f : X → S} {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}

abbrev curveCharts (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (s : S) : ChartedSpace ℂ (CurveFiber f s) where
  atlas := range (Common.chart (curveCoordinates A) (Common.fiber_nonempty genus) s)
  chartAt x := Common.chart (curveCoordinates A) (Common.fiber_nonempty genus) s x.val
  mem_chart_source := Common.chart_mem _ _ s
  chart_mem_atlas x := ⟨x.val,rfl⟩

/-- The actual differential moduli problem embeds in the irreducible
representation quotient. No horizontal frames or fundamental-group
presentation on the curve are supplied. -/
def monodromyEmbedding (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (L : ComplexLieChart e) (s : S) (o : CurveFiber f s) :
    Fiber L (curveCoordinates A) s ↪ Classes (LieCharts.ofComplex e L) o := by
  letI := curveCharts A genus s
  letI : LocallyPathConnectedSpace (CurveFiber f s) :=
    ChartedSpace.locallyPathConnectedSpace ℂ _
  letI : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
  letI : PathConnectedSpace (CurveFiber f s) := .of_locallyPathConnectedSpace
  exact (fiberEquivalence L (curveCoordinates A) s).toEmbedding.trans
    (flatClassEmbedding (LieCharts.ofComplex e L) o)

/-- The monodromy of each differential connection is computed by its
germ along every loop. Irreducibility is tested using the same proper
parabolics as for connections. Conjugacy is equivalent to actual
isomorphism. This comparison does not construct harmonic
reductions or a comparison of moduli-space topologies. -/
theorem flatGermMonodromy (f : X → S) (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (L : ComplexLieChart e) (s : S) (o : CurveFiber f s) :
    let C := curveCoordinates A
    let M := LieCharts.ofComplex e L
    ∃ F : Fiber L C s ↪ Classes M o, ∀ D : Object L C s,
      let a := germ D
      let ρ := representation a o
      (∃ h : irreducible M ρ, F (Quot.mk _ D) = Quotient.mk (orbit M o) ⟨ρ,h⟩) ∧
      (∀ p : Path o o, ∀ u v : G, ρ (FundamentalGroup.fromPath (.mk p)) * u = v ↔
        ∃ g : I → G, g 0 = u ∧ Follows a p g ∧ g 1 = v) ∧
      (∀ x : CurveFiber f s, ∀ᶠ y in 𝓝 x, ∃ p : Path.Homotopic.Quotient x y,
        transport a p = a.val x y) ∧
      ∀ E : Object L C s, Isom D E ↔ conjugate ρ (representation (germ E) o) := by
  intro C M
  let := curveCharts A genus s
  let : LocallyPathConnectedSpace (CurveFiber f s) :=
    ChartedSpace.locallyPathConnectedSpace ℂ _
  let : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
  let : PathConnectedSpace (CurveFiber f s) := .of_locallyPathConnectedSpace
  refine ⟨monodromyEmbedding A genus L s o,?_⟩
  intro D a ρ
  refine ⟨⟨irreducible_rep a o,rfl⟩,?_,?_,?_⟩
  · intro p u v
    change transport a (.mk p) * u = v ↔ _
    rw [← carry_mul]
    exact carry_iff a p _ _
  · intro x
    filter_upwards [local_path a a x] with y hy
    obtain ⟨p,h,_⟩ := hy
    exact ⟨p,h⟩
  · intro E
    exact (isom_iff D E).trans (GermContinuation.gauge_iff a (germ E) o)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
