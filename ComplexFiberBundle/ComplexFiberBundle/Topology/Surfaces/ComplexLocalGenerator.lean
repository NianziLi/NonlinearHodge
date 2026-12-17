import ComplexFiberBundle.Topology.Surfaces.TransportedFanChains

noncomputable section
open Set Metric Filter
open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {S : Type*} [TopologicalSpace S] {g : ℕ} (F : Space g .polygon ≃ₜ S)

/-- Passage from absolute to local chains on S keeps precisely those
triangles whose actual closed images contain the specified point. -/
def localChain (p : Inside g) (c : FaceBasis F → ℤ) (d : FaceBasis F) : ℤ := by
  classical
  exact if F (.face p) ∈ range d.val then c d else 0

lemma localChain_coeff (p : Inside g) (z : FaceBasis F → ℤ) (i : Side g) :
    localChain F p z (faceIndex F i) =
      restrictChain p (fun j => z (faceIndex F j)) i := by
  classical
  by_cases h : triangle i p.val.val
  · rw [localChain,ite_eq_left ((face_contains F p i).mpr h),restrictChain,ite_eq_left h]
  · rw [localChain,ite_eq_right ((face_contains F p i).not.mpr h),restrictChain,ite_eq_right h]

lemma push_localChain (p : Inside g) (z : H2 g .polygon .absolute) :
    localChain F p (pushH2 F .absolute z).val =
      (pushH2 F (.punctured p) (localImage p z)).val := by
  funext d
  obtain ⟨i,rfl⟩ := (faceIndex F).surjective d
  rw [localChain_coeff,pushH2_coeff]
  simp only [pushH2_coeff]
  rfl

def localize (p : Inside g) :
    CellularH2 F .absolute →+ CellularH2 F (.punctured p) where
  toFun z := ⟨localChain F p z.val,by
    obtain ⟨z,rfl⟩ := (pushH2 F .absolute).surjective z
    rw [push_localChain]
    exact (pushH2 F (.punctured p) (localImage p z)).property⟩
  map_zero' := by
    apply Subtype.ext
    funext d
    simp [localChain]
  map_add' z w := by
    apply Subtype.ext
    funext d
    classical
    by_cases h : F (.face p) ∈ range d.val <;> simp [localChain,h]

theorem localize_natural (p : Inside g) (z : H2 g .polygon .absolute) :
    localize F p (pushH2 F .absolute z) = pushH2 F (.punctured p) (localImage p z) :=
  Subtype.ext (push_localChain F p z)

theorem localize_bijective (p : Inside g) : Function.Bijective (localize F p) := by
  obtain ⟨_,_,_,h⟩ := cellularOrientation g
  have hb := (h p).1
  constructor
  · intro x y e
    obtain ⟨x,rfl⟩ := (pushH2 F .absolute).surjective x
    obtain ⟨y,rfl⟩ := (pushH2 F .absolute).surjective y
    rw [localize_natural,localize_natural] at e
    exact congrArg _ (hb.injective ((pushH2 F _).injective e))
  intro y
  obtain ⟨z,rfl⟩ := (pushH2 F (.punctured p)).surjective y
  obtain ⟨w,rfl⟩ := hb.surjective z
  exact ⟨_,localize_natural F p w⟩

def Generates {A : Cut g} (v : CellularH2 F A) : Prop :=
  ∀ w, ∃! n : ℤ, w = n • v

lemma push_generator {A : Cut g} {z : H2 g .polygon A} (hz : IntegralGenerator z) :
    Generates F (pushH2 F A z) := by
  intro w
  obtain ⟨w,rfl⟩ := (pushH2 F A).surjective w
  obtain ⟨n,hn,hu⟩ := hz w
  refine ⟨n,by rw [hn,map_zsmul],fun m hm => hu m ((pushH2 F A).injective ?_)⟩
  rw [map_zsmul]
  exact hm

lemma pushed_orientation_coeff (p : Inside g) (d : FaceBasis F)
    (hp : F (.face p) ∈ range d.val) :
    (pushH2 F (.punctured p) (qLocal p (diskOrientation p))).val d = 1 := by
  obtain ⟨i,rfl⟩ := (faceIndex F).surjective d
  rw [pushH2_coeff]
  change restrictChain p (fun _ => 1) i = 1
  rw [restrictChain,ite_eq_left ((face_contains F p i).mp hp)]

lemma localize_support (p : Inside g) (z : CellularH2 F .absolute) (d : FaceBasis F)
    (hp : F (.face p) ∉ range d.val) : (localize F p z).val d = 0 := by
  change localChain F p z.val d = 0
  rw [localChain,ite_eq_right hp]

theorem open_face_parameter (A : PositiveDisk g) (p : Inside g) :
    (A.homeo p.val).val ∈ ball (0:ℂ) 1 ∧
      A.openFace (A.homeo p.val).val = Space.face p := by
  refine ⟨(A.inside_iff _).mp ?_,?_⟩
  · rw [A.homeo.symm_apply_apply]
    exact p.property
  · have h : fillRoundDisk (A.homeo p.val).val = A.homeo p.val :=
      Subtype.ext (fill_value (A.homeo p.val).property)
    rw [PositiveDisk.openFace,PositiveDisk.project,Function.comp_apply,h,A.homeo.symm_apply_apply]
    exact chart_inside .polygon p

theorem faceImage_iff (z : S) :
    z ∉ removed F .graph ↔ ∃ p : Inside g, F (.face p) = z := by
  obtain ⟨x,rfl⟩ := F.surjective z
  rw [removed_iff]
  cases x with
  | rim a =>
    refine ⟨fun h => (h ⟨a,rfl⟩).elim,?_⟩
    rintro ⟨p,hp⟩
    cases F.injective hp
  | face p =>
    refine ⟨fun _ => ⟨p,rfl⟩,?_⟩
    rintro _ ⟨a,h⟩
    cases h

variable [ChartedSpace ℂ S]

/-- The local sign is tested by a complex coordinate on S, independently
of the cellular comparison homomorphism. A local coefficient n is positive
in the complex orientation when its multiple nπ equals the measured change
of argument of the secant of a rotating diameter. -/
def ComplexLocal (A : PositiveDisk g) (p : Inside g) (v : CellularH2 F (.punctured p)) : Prop :=
  ∀ d : FaceBasis F, F (.face p) ∈ range d.val →
    HasSecantAngle logSecants (F ∘ A.openFace) (A.homeo p.val).val
      ((v.val d : ℝ) * Real.pi)

/-- Local generators test an absolute class at every point of the open
face. Each localization is an isomorphism, so one point already detects it. -/
def Fundamental (A : PositiveDisk g) (v : CellularH2 F .absolute) : Prop :=
  ∀ p : Inside g, ComplexLocal F A p (localize F p v)

theorem positive_local (A : PositiveDisk g) (ha : PositiveOnFace F A) (p : Inside g) :
    ComplexLocal F A p (pushH2 F (.punctured p) (qLocal p (diskOrientation p))) := by
  intro d hd
  rw [pushed_orientation_coeff F p d hd,Int.cast_one,one_mul]
  exact ha _ (open_face_parameter A p).1

lemma local_equation (A : PositiveDisk g) (p : Inside g)
    {u v : CellularH2 F (.punctured p)} (hu : ComplexLocal F A p u)
    (hv : ComplexLocal F A p v) (d : FaceBasis F) (hd : F (.face p) ∈ range d.val) :
    u.val d = v.val d := by
  have he := (hu d hd).unique (hv d hd)
  exact Int.cast_injective (α:=ℝ) (mul_right_cancel₀ Real.pi_pos.ne' he)

theorem local_unique (A : PositiveDisk g) (p : Inside g)
    {u v : CellularH2 F (.punctured p)} (hu : ComplexLocal F A p u)
    (hv : ComplexLocal F A p v) : u = v := by
  apply Subtype.ext
  funext d
  by_cases hd : F (.face p) ∈ range d.val
  · exact local_equation F A p hu hv d hd
  obtain ⟨x,rfl⟩ := (localize_bijective F p).surjective u
  obtain ⟨y,rfl⟩ := (localize_bijective F p).surjective v
  rw [localize_support _ _ _ _ hd,localize_support _ _ _ _ hd]

theorem fundamental_unique (A : PositiveDisk g) {u v : CellularH2 F .absolute}
    (hu : Fundamental F A u) (hv : Fundamental F A v) : u = v := by
  let p : Inside g := ⟨centre g,by
    change (if (none : Node g) = none then (1:ℝ) else 0) ≠ 0
    simp⟩
  exact (localize_bijective F p).injective (local_unique F A p (hu p) (hv p))

end ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
end
