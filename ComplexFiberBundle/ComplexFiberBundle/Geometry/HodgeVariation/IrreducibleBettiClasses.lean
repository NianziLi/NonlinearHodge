import ComplexFiberBundle.Geometry.HodgeVariation.FlatGermMonodromy

noncomputable section
open Set Filter
open scoped Topology unitInterval
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.GermContinuation

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G X : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace X] {L : LieCharts G} {x y z : X}

/-- Small simply connected neighborhoods, obtained from the curve atlas. -/
theorem disk_exists [ChartedSpace ℂ X] (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U := by
  let c := chartAt ℂ x
  have hx : x ∈ c.source := mem_chart_source ℂ x
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hx))
  let b := Metric.ball (c x) r
  let e := c.symm.restrOpen b Metric.isOpen_ball
  have hb : c x ∈ b := Metric.mem_ball_self hr
  have he : c x ∈ e.source := ⟨c.map_source hx,hb⟩
  refine ⟨e.target,e.open_target,?_,?_⟩
  · have hz : c.symm (c x) ∈ e.target := e.map_source he
    rwa [c.left_inv hx] at hz
  · have h : e.source = b := inter_eq_right.mpr hs
    have : SimplyConnectedSpace e.source := by
      rw [h]
      have : ContractibleSpace b := (convex_ball (c x) r).contractibleSpace ⟨c x,hb⟩
      infer_instance
    exact e.toHomeomorphSourceTarget.symm.toHomotopyEquiv.simplyConnectedSpace

theorem paths_in_disk {U : Set X} (hU : IsSimplyConnected U)
    (p q : Path x y) (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) :
    Path.Homotopic.Quotient.mk p = .mk q := by
  have hx : x ∈ U := p.source ▸ hp 0
  have hy : y ∈ U := p.target ▸ hp 1
  let P : Path (⟨x,hx⟩ : U) ⟨y,hy⟩ :=
    { toFun t := ⟨p t,hp t⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let Q : Path (⟨x,hx⟩ : U) ⟨y,hy⟩ :=
    { toFun t := ⟨q t,hq t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  exact Path.Homotopic.Quotient.eq.mpr
    (((simply_connected_iff_paths_homotopic'.mp hU).2 P Q).map
      ⟨Subtype.val,continuous_subtype_val⟩)

theorem stays_near (p : Path x y) (t : I) {U : Set X} (hu : U ∈ 𝓝 (p t)) :
    ∀ᶠ s in 𝓝 t, ∀ u, (p.subpath t s) u ∈ U := by
  have hc : Continuous (fun z : I × I => (p.subpath t z.1) z.2) :=
    p.subpath_continuous_family.comp (continuous_const.prodMk continuous_id')
  have h : ∀ᶠ s in 𝓝 t, ∀ u ∈ (univ : Set I), (p.subpath t s) u ∈ U := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro u _
    apply (hc.continuousAt (x := (t,u))).eventually
    simp only [Path.subpath_self, Path.refl_apply]
    exact hu
  exact h.mono fun s hs u => hs u trivial

variable [PathConnectedSpace X] {o : X}

/-- The choice of reference paths is normalized at the basepoint. -/
def basedRoute (o x : X) : Path.Homotopic.Quotient o x := by
  classical
  exact if h : x = o then h.symm ▸ Path.Homotopic.Quotient.refl o else route o x

theorem based_self (o : X) : basedRoute o o = .refl o := by
  simp [basedRoute]

variable (ρ : FundamentalGroup X o →* G)

def along (p : Path.Homotopic.Quotient x y) : G :=
  ρ (FundamentalGroup.fromPath (((basedRoute o x).trans p).trans (basedRoute o y).symm))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem along_refl (x : X) : along ρ (.refl x) = 1 := by
  unfold along
  rw [Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.trans_symm]
  exact ρ.map_one

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem along_loop (p : Path.Homotopic.Quotient o o) :
    along ρ p = ρ (FundamentalGroup.fromPath p) := by
  have he : (Path.Homotopic.Quotient.refl o).symm = .refl o := by
    have h := Path.Homotopic.Quotient.trans_symm (.refl o)
    rwa [Path.Homotopic.Quotient.refl_trans] at h
  simp [along,based_self,he]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem along_trans (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    along ρ (p.trans q) = along ρ q * along ρ p := by
  unfold along
  rw [← map_mul]
  apply congrArg ρ
  change FundamentalGroup.fromPath _ = FundamentalGroup.fromPath
    ((((basedRoute o x).trans p).trans (basedRoute o y).symm).trans
      (((basedRoute o y).trans q).trans (basedRoute o z).symm))
  apply congrArg FundamentalGroup.fromPath
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (basedRoute o y).symm,
    Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem along_cast (p : Path x y) {x' y' : X} (h : x' = x) (k : y' = y) :
    along ρ (.mk (p.cast h k)) = along ρ (.mk p) := by
  subst x' y'
  rfl

variable [ChartedSpace ℂ X]

def disk (x : X) : Set X := (disk_exists x).choose

omit [PathConnectedSpace X] in
theorem disk_open (x : X) : IsOpen (disk x) := (disk_exists x).choose_spec.1

omit [PathConnectedSpace X] in
theorem disk_center (x : X) : x ∈ disk x := (disk_exists x).choose_spec.2.1

omit [PathConnectedSpace X] in
theorem disk_simple (x : X) : IsSimplyConnected (disk x) := (disk_exists x).choose_spec.2.2

theorem short_exists (x y : X) : ∃ p : Path x y, y ∈ disk x → ∀ t, p t ∈ disk x := by
  by_cases hy : y ∈ disk x
  · obtain ⟨p,hp⟩ := (disk_simple x).isPathConnected.joinedIn x (disk_center x) y hy
    exact ⟨p,fun _ => hp⟩
  · exact ⟨PathConnectedSpace.somePath x y, fun h => (hy h).elim⟩

def short (x y : X) : Path x y := (short_exists x y).choose

def coefficient (x y : X) : G := along ρ (.mk (short x y))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem coefficient_path (p : Path x y) (hp : ∀ t, p t ∈ disk x) :
    coefficient ρ x y = along ρ (.mk p) := by
  have hy : y ∈ disk x := p.target ▸ hp 1
  exact congrArg (along ρ) (paths_in_disk (disk_simple x) _ p
    ((short_exists x y).choose_spec hy) hp)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem coefficient_refl (x : X) : coefficient ρ x x = 1 :=
  (coefficient_path ρ (.refl x) (fun _ => disk_center x)).trans (along_refl ρ x)

/- The second short path can be chosen in the intersection of both
disks; this avoids any compatibility requirement on the choices. -/
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem coefficient_cocycle (x : X) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, coefficient ρ y z * coefficient ρ x y = coefficient ρ x z := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ _
  filter_upwards [(disk_open x).mem_nhds (disk_center x)] with y hy
  obtain ⟨U,⟨hu,hc⟩,hs⟩ := (path_connected_basis y).mem_iff.mp
    (inter_mem ((disk_open x).mem_nhds hy) ((disk_open y).mem_nhds (disk_center y)))
  filter_upwards [hu] with z hz
  obtain ⟨q,hq⟩ := hc.joinedIn y (mem_of_mem_nhds hu) z hz
  have hp : ∀ t, short x y t ∈ disk x := (short_exists x y).choose_spec hy
  have h : ∀ t, ((short x y).trans q) t ∈ disk x := by
    rw [← range_subset_iff,Path.trans_range]
    exact union_subset (range_subset_iff.mpr hp) (range_subset_iff.mpr (fun t => (hs (hq t)).1))
  rw [coefficient_path ρ q (fun t => (hs (hq t)).2),coefficient_path ρ _ h,
    Path.Homotopic.Quotient.mk_trans,along_trans]
  rfl

/- Along a path the transport to the variable endpoint satisfies the
local equation of the connection. -/
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem along_law (p : Path x y) (t : I) :
    ∀ᶠ s in 𝓝 t, along ρ (.mk (p.subpath 0 s)) =
      coefficient ρ (p t) (p s) * along ρ (.mk (p.subpath 0 t)) := by
  filter_upwards [stays_near p t ((disk_open _).mem_nhds (disk_center _))] with s hs
  rw [coefficient_path ρ _ hs,← along_trans,Path.Homotopic.mk_subpath_trans_mk_subpath]

omit [IsTopologicalGroup G] in
theorem parabolic_one (l : ℂ → G) : InParabolic l 1 :=
  ⟨1,by simpa using (tendsto_const_nhds (x := (1:G)) (f := 𝓝[≠] (0:ℂ)))⟩

theorem parabolic_mul {l : ℂ → G} {u v : G} (hu : InParabolic l u)
    (hv : InParabolic l v) : InParabolic l (u * v) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  refine ⟨a*b,?_⟩
  simpa only [mul_assoc,inv_mul_cancel_left] using ha.mul hb

theorem parabolic_inv {l : ℂ → G} {u : G} (hu : InParabolic l u) :
    InParabolic l u⁻¹ := by
  obtain ⟨a,ha⟩ := hu
  refine ⟨a⁻¹,?_⟩
  simpa only [mul_inv_rev, inv_inv, mul_assoc] using ha.inv

/-- A horizontal reduction of the constructed germ yields a reduction
of every based loop by the same frame. Membership in the parabolic
along each partial path is locally constant in the endpoint time. -/
theorem reduction_loop (l : ℂ → G) (r : X → G)
    (hr : ∀ x, ∀ᶠ y in 𝓝 x, InParabolic l ((r y)⁻¹ * coefficient ρ x y * r x))
    (p : Path o o) :
    InParabolic l ((r o)⁻¹ * ρ (FundamentalGroup.fromPath (.mk p)) * r o) := by
  let m (t : I) := (r (p t))⁻¹ * along ρ (.mk (p.subpath 0 t)) * r o
  have hc : IsLocallyConstant (fun t => InParabolic l (m t)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    filter_upwards [along_law ρ p t, p.continuous.continuousAt.eventually (hr (p t))]
      with s hs h
    let b := (r (p s))⁻¹ * coefficient ρ (p t) (p s) * r (p t)
    have he : m s = b * m t := by
      simp only [m,b,hs,mul_assoc,mul_inv_cancel_left]
    rw [he]
    apply propext
    exact ⟨fun h' => by
      have hb : InParabolic l b := h
      simpa only [inv_mul_cancel_left] using parabolic_mul (parabolic_inv hb) h',
      fun h' => parabolic_mul h h'⟩
  have h0 : InParabolic l (m 0) := by
    unfold m
    rw [Path.subpath_self,show along ρ (.mk (Path.refl (p 0))) = 1 from along_refl ρ _,
      mul_one,p.source,inv_mul_cancel]
    exact parabolic_one l
  have h1 : InParabolic l (m 1) := (hc.apply_eq_of_preconnectedSpace 0 1).mp h0
  unfold m at h1
  rwa [Path.subpath_zero_one, along_cast, along_loop,p.target] at h1

/-- Irreducibility of the input representation suffices to exclude all
horizontal reductions to proper cocharacter parabolics. -/
def fromRepresentation (hρ : irreducible L ρ) : Connection L X := by
  refine ⟨coefficient ρ, coefficient_refl ρ, coefficient_cocycle ρ,?_⟩
  rintro l hl hp ⟨r,hr⟩
  apply hρ l hl hp (r o)
  intro γ
  change InParabolic l ((r o)⁻¹ * ρ (FundamentalGroup.fromPath γ.asHom) * r o)
  generalize γ.asHom = q
  obtain ⟨p⟩ := q
  exact reduction_loop ρ l r hr p

theorem recover_transport (hρ : irreducible L ρ) (p : Path.Homotopic.Quotient x y) :
    transport (fromRepresentation ρ hρ) p = along ρ p := by
  obtain ⟨p⟩ := p
  apply (carry_iff (fromRepresentation ρ hρ) p 1 _).mpr
  refine ⟨fun t => along ρ (.mk (p.subpath 0 t)),?_,along_law ρ p,?_⟩
  · change along ρ (.mk (p.subpath 0 0)) = 1
    rw [Path.subpath_self]
    exact along_refl ρ _
  · change along ρ (.mk (p.subpath 0 1)) = along ρ (.mk p)
    rw [Path.subpath_zero_one,along_cast]

theorem recover_representation (hρ : irreducible L ρ) :
    representation (fromRepresentation ρ hρ) o = ρ := by
  ext γ
  exact (recover_transport ρ hρ γ.asHom).trans (along_loop ρ γ.asHom)

/-- Every irreducible class occurs. The representatives even have
literal equality of monodromy with the input representation. -/
theorem ontoBetti [LocallyPathConnectedSpace X] (M : LieCharts G) (x : X) :
    Function.Surjective (flatClassEmbedding M x) := by
  intro c
  obtain ⟨⟨τ,hτ⟩⟩ := c
  refine ⟨Quot.mk _ (fromRepresentation τ hτ),?_⟩
  apply congrArg (Quotient.mk (orbit M x))
  exact Subtype.ext (recover_representation τ hτ)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.GermContinuation

open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

open GermContinuation

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {f : X → S} {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}

/-- Monodromy gives a bijection on the full curve fiber before restriction
to either smooth locus. The inverse takes each irreducible representation
to a flat differential class, whose parallel transport germ class contains
a representative with precisely the prescribed monodromy. -/
theorem irreducibleBettiClasses (f : X → S) (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (L : ComplexLieChart e) (s : S) (o : CurveFiber f s) :
    let C := curveCoordinates A
    let M := LieCharts.ofComplex e L
    ∃ F : Fiber L C s ≃ Classes M o, (∀ u, F u = monodromyEmbedding A genus L s o u) ∧
      ∀ (ρ : FundamentalGroup (CurveFiber f s) o →* G) (hρ : irreducible M ρ),
        ∃ a : Connection M (CurveFiber f s), representation a o = ρ ∧
          fiberEquivalence L C s (F.symm (Quotient.mk (orbit M o) ⟨ρ,hρ⟩)) = Quot.mk _ a := by
  intro C M
  let := curveCharts A genus s
  let : LocallyPathConnectedSpace (CurveFiber f s) :=
    ChartedSpace.locallyPathConnectedSpace ℂ _
  let : ConnectedSpace (CurveFiber f s) := (genus s).choose_spec.2.1
  let : PathConnectedSpace (CurveFiber f s) := .of_locallyPathConnectedSpace
  let B := flatClassEmbedding M o
  let E := Equiv.ofBijective B ⟨B.injective,ontoBetti M o⟩
  let F := (fiberEquivalence L C s).trans E
  refine ⟨F,fun _ => rfl,?_⟩
  intro ρ hρ
  let a := fromRepresentation ρ hρ
  have ha : representation a o = ρ := recover_representation ρ hρ
  refine ⟨a,ha,?_⟩
  apply E.injective
  change F (F.symm _) = _
  rw [F.apply_symm_apply]
  apply congrArg (Quotient.mk (orbit M o))
  exact Subtype.ext ha.symm

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
