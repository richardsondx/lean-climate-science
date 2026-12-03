import Init

/-!
# Climate science, core

Textbook rules for the first gap problems, in Lean core only.
Every proof is complete.
-/

namespace ClimateScience.Core

/-! ## Problem 1: Planetary energy balance temperature

Rule: a planet absorbs solar flux `S * (1 - albedo)` over its disc and
re-radiates over its whole sphere, area 4 times the disc. Balance needs
absorbed flux per unit surface = `S * (1 - albedo) / 4`.
We work in whole percent for albedo and whole W/m^2 for the solar
constant, so the numerator `S * (100 - albedoPct)` is exact in Nat.
-/

/-- Solar constant in W/m^2, rounded textbook value. -/
def solarConstant : Nat := 1360

/-- Absorbed flux numerator: `solarConstant * (100 - albedoPct)`.
Divide by 100 for the albedo fraction and by 4 for the sphere. -/
def absorbedNumerator (albedoPct : Nat) : Nat :=
  solarConstant * (100 - albedoPct)

/-- Earth albedo is about 30 percent. -/
def earthAlbedoPct : Nat := 30

theorem absorbed_earth : absorbedNumerator earthAlbedoPct = 95200 := by
  rfl

theorem absorbed_no_albedo : absorbedNumerator 0 = 136000 := by
  rfl

theorem absorbed_full_albedo : absorbedNumerator 100 = 0 := by
  rfl

/-- Higher albedo never increases absorbed flux, for albedo at most 100. -/
theorem absorbed_mono {a b : Nat} (ha : a ≤ 100) (hb : b ≤ 100) (h : a ≤ b) :
    absorbedNumerator b ≤ absorbedNumerator a := by
  unfold absorbedNumerator solarConstant
  omega

/-- Balance check in numerator units: absorbed equals outgoing. -/
def isBalanced (albedoPct outgoingNumerator : Nat) : Prop :=
  absorbedNumerator albedoPct = outgoingNumerator

theorem earth_balanced : isBalanced earthAlbedoPct 95200 := by
  unfold isBalanced
  exact absorbed_earth

/-! ## Problem 2: Greenhouse gas absorption bands

Rule: greenhouse gases absorb infrared in specific bands and are
transparent in the atmospheric window (about 8 to 12 micrometres).
Carbon dioxide absorbs strongly near 15 micrometres, methane near
7.7 micrometres (modelled here by the 8 band edge as absorbing for
water vapour and not for carbon dioxide in the window).
Bands are modelled as whole micrometre labels 8, 12, and 15.
-/

inductive GreenhouseGas where
  | carbonDioxide | methane | waterVapour
  deriving DecidableEq, Repr

/-- Does the gas absorb infrared at this wavelength (micrometres)? -/
def absorbsAt : GreenhouseGas → Nat → Bool
  | .carbonDioxide, 15 => true
  | .carbonDioxide, _ => false
  | .methane, 8 => true
  | .methane, _ => false
  | .waterVapour, 8 => true
  | .waterVapour, 12 => true
  | .waterVapour, 15 => true
  | .waterVapour, _ => false

theorem co2_absorbs_15 : absorbsAt .carbonDioxide 15 = true := by rfl

theorem co2_window_transparent : absorbsAt .carbonDioxide 12 = false := by rfl

theorem co2_window8_transparent : absorbsAt .carbonDioxide 8 = false := by rfl

theorem methane_absorbs_8 : absorbsAt .methane 8 = true := by rfl

theorem methane_not_15 : absorbsAt .methane 15 = false := by rfl

theorem water_absorbs_12 : absorbsAt .waterVapour 12 = true := by rfl

/-- Number of the three sampled bands a gas absorbs in. -/
def absorbedBandCount (g : GreenhouseGas) : Nat :=
  [8, 12, 15].filter (fun w => absorbsAt g w) |>.length

theorem co2_band_count : absorbedBandCount .carbonDioxide = 1 := by rfl

theorem water_band_count : absorbedBandCount .waterVapour = 3 := by rfl

/-! ## Problem 3: Albedo feedback sign

Rule: a rise in albedo reflects more sunlight, so absorbed flux falls
and the surface cools: the plain albedo feedback is damping
(negative). The ice albedo loop is the opposite case: warming melts
ice, albedo falls, absorption rises, so that loop is amplifying.
Signs are +1 for amplifying and -1 for damping, as in Floor.
-/

inductive FeedbackKind where
  | albedoIncrease | iceMelt
  deriving DecidableEq, Repr

/-- Sign factor of each feedback: -1 damping, +1 amplifying. -/
def feedbackFactor : FeedbackKind → Int
  | .albedoIncrease => -1
  | .iceMelt => 1

theorem albedo_feedback_damping : feedbackFactor .albedoIncrease = -1 := by rfl

theorem ice_feedback_amplifying : feedbackFactor .iceMelt = 1 := by rfl

/-- Temperature contribution of a feedback: factor times magnitude. -/
def feedbackEffect (k : FeedbackKind) (magnitude : Int) : Int :=
  feedbackFactor k * magnitude

theorem albedo_effect_cools (m : Int) (hm : 0 < m) :
    feedbackEffect .albedoIncrease m < 0 := by
  show (-1 : Int) * m < 0
  omega

theorem ice_effect_warms (m : Int) (hm : 0 < m) :
    0 < feedbackEffect .iceMelt m := by
  show (0 : Int) < 1 * m
  omega

theorem albedo_effect_value : feedbackEffect .albedoIncrease 5 = -5 := by rfl

/-! ## Problem 4: Stefan-Boltzmann emission step

Rule: emitted flux is `sigma * T^4`. Doubling the absolute temperature
multiplies emission by `2^4 = 16`. We prove the fourth-power step in
Nat with sigma scaled to 1 unit, which isolates the T^4 law.
-/

/-- Emission in scaled units: `T^4`, written as `t * t * t * t`. -/
def emission (t : Nat) : Nat := t * t * t * t

theorem emission_one : emission 1 = 1 := by rfl

theorem emission_two : emission 2 = 16 := by rfl

theorem emission_doubling (t : Nat) : emission (2 * t) = 16 * emission t := by
  unfold emission
  have h : (2 * t) * (2 * t) * (2 * t) * (2 * t)
      = (2 * 2 * 2 * 2) * (t * t * t * t) := by ac_rfl
  rw [h]

/-! ## Problem 5: Radiative forcing from carbon dioxide doubling

Rule: the forcing from carbon dioxide is logarithmic in concentration,
`Delta F = 5.35 * ln(C / C0)` W/m^2. Each doubling of concentration
therefore adds the same forcing, `5.35 * ln 2`, about 3.7 W/m^2.
We record forcing in tenths of a W/m^2, so one doubling is 37 units,
and `n` doublings give `37 * n` units: equal steps per doubling is
exactly the recorded form of the logarithmic law.
-/

/-- Forcing from one doubling of carbon dioxide, in tenths of a W/m^2. -/
def co2DoublingForcingTenths : Nat := 37

/-- Forcing after `n` doublings, in tenths of a W/m^2. -/
def co2ForcingTenths (doublings : Nat) : Nat :=
  co2DoublingForcingTenths * doublings

theorem co2_forcing_no_doubling : co2ForcingTenths 0 = 0 := by rfl

theorem co2_forcing_one_doubling : co2ForcingTenths 1 = 37 := by rfl

theorem co2_forcing_two_doublings : co2ForcingTenths 2 = 74 := by rfl

/-- Each extra doubling adds the same forcing: the logarithmic step. -/
theorem co2_forcing_step (n : Nat) :
    co2ForcingTenths (n + 1) = co2ForcingTenths n + 37 := by
  unfold co2ForcingTenths co2DoublingForcingTenths
  omega

/-- Forcing from doublings is positive as soon as there is a doubling. -/
theorem co2_forcing_pos {n : Nat} (hn : 0 < n) : 0 < co2ForcingTenths n := by
  unfold co2ForcingTenths co2DoublingForcingTenths
  omega

/-- More doublings never give less forcing. -/
theorem co2_forcing_mono {a b : Nat} (h : a ≤ b) :
    co2ForcingTenths a ≤ co2ForcingTenths b := by
  unfold co2ForcingTenths co2DoublingForcingTenths
  omega

/-- Doubling from a doubled level adds the same step again:
forcing is a function of the ratio, not the starting level. -/
theorem co2_forcing_ratio_step (start : Nat) :
    co2ForcingTenths (start + 1) - co2ForcingTenths start = 37 := by
  rw [co2_forcing_step]
  omega

/-! ## Problem 6: Blackbody peak shift, Wien law

Rule: the wavelength where a blackbody emits most obeys Wien's law,
`peak wavelength * temperature = b`, with `b` about 2898
micrometre kelvin. Hotter bodies peak at shorter wavelengths.
We record the law in whole micrometres and whole kelvin with
`b = 2898`, so a peak pair is a pair whose product is 2898.
-/

/-- Wien constant in micrometre kelvin, rounded textbook value. -/
def wienConstant : Nat := 2898

/-- A wavelength (micrometres) is the peak for a temperature (kelvin)
when their product is the Wien constant. -/
def isWienPeak (wavelength temp : Nat) : Prop :=
  wavelength * temp = wienConstant

theorem wien_peak_2898K : isWienPeak 1 2898 := by
  unfold isWienPeak wienConstant
  rfl

theorem wien_peak_1449K : isWienPeak 2 1449 := by
  unfold isWienPeak wienConstant
  rfl

theorem wien_peak_966K : isWienPeak 3 966 := by
  unfold isWienPeak wienConstant
  rfl

/-- The recorded shift on textbook examples: doubling the temperature
from 1449 K to 2898 K halves the peak wavelength from 2 to 1. -/
theorem wien_shift_example : isWienPeak 2 1449 ∧ isWienPeak 1 2898 ∧ 1 < 2 := by
  exact ⟨wien_peak_1449K, wien_peak_2898K, by omega⟩

/-- General shift: of two Wien peaks, the hotter body peaks at the
strictly shorter wavelength. -/
theorem wien_hotter_shorter {l1 l2 t1 t2 : Nat}
    (h1 : isWienPeak l1 t1) (h2 : isWienPeak l2 t2)
    (hl1 : 0 < l1) (ht : t1 < t2) : l2 < l1 := by
  unfold isWienPeak wienConstant at h1 h2
  cases Nat.lt_or_ge l2 l1 with
  | inl h => exact h
  | inr hge =>
    exfalso
    have hle : l1 * t2 ≤ l2 * t2 := Nat.mul_le_mul_right t2 hge
    have hlt : l1 * t1 < l1 * t2 :=
      Nat.mul_lt_mul_of_pos_left ht hl1
    omega

/-! ## Problem 7: Solar insolation by latitude

Rule: the solar flux on a horizontal surface falls off with the
cosine of latitude: full at the equator, half at 60 degrees where
`cos 60 = 1/2`, and zero at the pole. We record insolation as a
percentage of the equatorial value at the textbook latitudes
0, 60, and 90 degrees.
-/

/-- Insolation at a latitude, as a percentage of the equatorial value,
recorded at the textbook latitudes 0, 60, and 90 degrees. -/
def insolationPct : Nat → Nat
  | 0 => 100
  | 60 => 50
  | 90 => 0
  | _ => 0

theorem insolation_equator : insolationPct 0 = 100 := by rfl

theorem insolation_sixty : insolationPct 60 = 50 := by rfl

theorem insolation_pole : insolationPct 90 = 0 := by rfl

/-- At 60 degrees the surface receives exactly half the equatorial flux. -/
theorem insolation_sixty_half : 2 * insolationPct 60 = insolationPct 0 := by rfl

/-- The equator receives strictly more than 60 degrees, which receives
strictly more than the pole: insolation falls with latitude. -/
theorem insolation_falls :
    insolationPct 90 < insolationPct 60 ∧ insolationPct 60 < insolationPct 0 := by
  exact ⟨by decide, by decide⟩

/-- No recorded latitude receives more than the equator. -/
theorem insolation_le_equator (lat : Nat) : insolationPct lat ≤ 100 := by
  unfold insolationPct
  split <;> omega

/-! ## Problem 8: Aerosol cooling sign

Rule: aerosols reflect sunlight back to space, so their direct
radiative forcing is negative: they cool. More aerosol loading gives
a larger cooling magnitude, and no aerosols give no forcing.
We record the forcing in tenths of a W/m^2 as a signed value,
`-loading`, for a loading measured in the same units.
-/

/-- Aerosol forcing in tenths of a W/m^2 for a given loading:
always the negative of the loading. -/
def aerosolForcingTenths (loading : Nat) : Int := -(loading : Int)

theorem aerosol_forcing_none : aerosolForcingTenths 0 = 0 := by
  unfold aerosolForcingTenths
  rfl

theorem aerosol_forcing_value : aerosolForcingTenths 5 = -5 := by
  unfold aerosolForcingTenths
  rfl

/-- Any positive aerosol loading cools: its forcing is negative. -/
theorem aerosol_cools {loading : Nat} (h : 0 < loading) :
    aerosolForcingTenths loading < 0 := by
  unfold aerosolForcingTenths
  omega

/-- More aerosol loading never warms: forcing is nonincreasing. -/
theorem aerosol_forcing_mono {a b : Nat} (h : a ≤ b) :
    aerosolForcingTenths b ≤ aerosolForcingTenths a := by
  unfold aerosolForcingTenths
  omega

/-- The cooling magnitude equals the loading. -/
theorem aerosol_magnitude (loading : Nat) :
    -aerosolForcingTenths loading = (loading : Int) := by
  unfold aerosolForcingTenths
  simp

/-! ## Problem 9: Atmospheric layer order

Rule: from the surface upward the layers are troposphere,
stratosphere, mesosphere, thermosphere, exosphere. Their base
altitudes rise in that order: about 0, 12, 50, 85, and 600 km.
We record the order index and the base altitude for each layer.
-/

inductive AtmoLayer where
  | troposphere | stratosphere | mesosphere | thermosphere | exosphere
  deriving DecidableEq, Repr

/-- Position of a layer in the upward order, starting at 0. -/
def layerIndex : AtmoLayer → Nat
  | .troposphere => 0
  | .stratosphere => 1
  | .mesosphere => 2
  | .thermosphere => 3
  | .exosphere => 4

/-- Base altitude of a layer in kilometres, textbook values. -/
def layerBaseKm : AtmoLayer → Nat
  | .troposphere => 0
  | .stratosphere => 12
  | .mesosphere => 50
  | .thermosphere => 85
  | .exosphere => 600

theorem layer_order_tropo_strato :
    layerIndex .troposphere < layerIndex .stratosphere := by decide

theorem layer_order_strato_meso :
    layerIndex .stratosphere < layerIndex .mesosphere := by decide

theorem layer_base_rises :
    layerBaseKm .troposphere < layerBaseKm .stratosphere ∧
    layerBaseKm .stratosphere < layerBaseKm .mesosphere ∧
    layerBaseKm .mesosphere < layerBaseKm .thermosphere ∧
    layerBaseKm .thermosphere < layerBaseKm .exosphere := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- A higher order index never has a lower recorded base altitude
on the adjacent textbook pairs, and the exosphere is highest. -/
theorem exosphere_highest :
    layerBaseKm .exosphere = 600 ∧
    layerIndex .exosphere = 4 := by
  exact ⟨by rfl, by rfl⟩

/-! ## Problem 10: Adiabatic lapse rate

Rule: unsaturated rising air cools at the dry adiabatic lapse rate,
about 9.8 degrees per kilometre; the average environmental lapse
rate is about 6.5 degrees per kilometre. Temperature therefore
falls with height. We record rates in tenths of a degree per
kilometre (98 and 65) and temperatures in tenths of a degree,
as signed values so cooling below zero is representable.
-/

/-- Dry adiabatic lapse rate in tenths of a degree per kilometre. -/
def dryLapseTenthsPerKm : Nat := 98

/-- Environmental lapse rate in tenths of a degree per kilometre. -/
def envLapseTenthsPerKm : Nat := 65

/-- Temperature drop in tenths of a degree after rising `km`
kilometres at a given lapse rate. -/
def lapseDropTenths (rate km : Nat) : Nat := rate * km

/-- Temperature in tenths of a degree at height `km`, from a
surface temperature, cooling at the given lapse rate. -/
def tempTenthsAt (surfaceTenths rate km : Nat) : Int :=
  (surfaceTenths : Int) - (lapseDropTenths rate km : Int)

theorem dry_lapse_one_km : lapseDropTenths dryLapseTenthsPerKm 1 = 98 := by rfl

theorem env_lapse_one_km : lapseDropTenths envLapseTenthsPerKm 1 = 65 := by rfl

/-- The dry rate cools faster than the environmental rate. -/
theorem dry_cools_faster : envLapseTenthsPerKm < dryLapseTenthsPerKm := by decide

theorem temp_at_surface (surface rate : Nat) :
    tempTenthsAt surface rate 0 = (surface : Int) := by
  unfold tempTenthsAt lapseDropTenths
  simp

theorem temp_dry_1km : tempTenthsAt 150 dryLapseTenthsPerKm 1 = 52 := by
  unfold tempTenthsAt lapseDropTenths dryLapseTenthsPerKm
  rfl

/-- Temperature falls with height at any positive lapse rate. -/
theorem temp_falls_with_height {surface rate km : Nat}
    (hr : 0 < rate) (hk : 0 < km) :
    tempTenthsAt surface rate km < (surface : Int) := by
  unfold tempTenthsAt lapseDropTenths
  have h : 0 < ((rate * km : Nat) : Int) := by exact_mod_cast Nat.mul_pos hr hk
  omega

/-- The drop grows with height: more kilometres, at least as much drop. -/
theorem lapse_drop_mono {rate a b : Nat} (h : a ≤ b) :
    lapseDropTenths rate a ≤ lapseDropTenths rate b := by
  unfold lapseDropTenths
  exact Nat.mul_le_mul_left rate h

/-! ## Problem 11: Hadley cell direction

Rule: in each Hadley cell air rises near the equator, moves
poleward aloft, sinks near 30 degrees latitude, and returns
equatorward at the surface. We record the vertical motion sign
(+1 rising, -1 sinking, 0 elsewhere in the cell model) and the
surface return direction at the textbook latitudes 0 and 30.
-/

/-- Vertical motion sign at a latitude in the Hadley model:
+1 rising at the equator, -1 sinking at 30 degrees, 0 otherwise. -/
def verticalMotionSign : Nat → Int
  | 0 => 1
  | 30 => -1
  | _ => 0

/-- Surface flow direction sign: -1 means equatorward (toward
lower latitude) for the return branch inside the cell. -/
def surfaceFlowSign : Nat → Int
  | 30 => -1
  | _ => 0

theorem hadley_rises_at_equator : verticalMotionSign 0 = 1 := by rfl

theorem hadley_sinks_at_thirty : verticalMotionSign 30 = -1 := by rfl

theorem hadley_rise_opposes_sink :
    verticalMotionSign 0 = -verticalMotionSign 30 := by rfl

theorem hadley_surface_return_equatorward : surfaceFlowSign 30 = -1 := by rfl

/-- Rising at the equator and sinking at 30 degrees are strict
opposites: the cell is a closed overturning loop in sign. -/
theorem hadley_cell_signs :
    0 < verticalMotionSign 0 ∧ verticalMotionSign 30 < 0 := by
  exact ⟨by decide, by decide⟩

/-! ## Problem 12: Jet stream from temperature gradient

Rule: a stronger pole to equator temperature gradient drives a
stronger jet stream (the thermal wind relation): no gradient
means no jet in this model, and the jet speed grows in
proportion to the gradient. We record the gradient in whole
degrees and the jet speed in the same scaled units with factor 3.
-/

/-- Jet speed for a temperature gradient, scaled: 3 units of
speed per unit of gradient. -/
def jetSpeed (gradient : Nat) : Nat := 3 * gradient

theorem jet_none_no_gradient : jetSpeed 0 = 0 := by rfl

theorem jet_speed_value : jetSpeed 10 = 30 := by rfl

/-- A positive temperature gradient gives a positive jet speed. -/
theorem jet_pos {g : Nat} (hg : 0 < g) : 0 < jetSpeed g := by
  unfold jetSpeed
  omega

/-- A stronger gradient never gives a weaker jet. -/
theorem jet_mono {a b : Nat} (h : a ≤ b) : jetSpeed a ≤ jetSpeed b := by
  unfold jetSpeed
  omega

/-- Doubling the gradient doubles the jet speed. -/
theorem jet_doubling (g : Nat) : jetSpeed (2 * g) = 2 * jetSpeed g := by
  unfold jetSpeed
  omega

/-- Each extra unit of gradient adds the same jet speed step. -/
theorem jet_step (g : Nat) : jetSpeed (g + 1) = jetSpeed g + 3 := by
  unfold jetSpeed
  omega

/-! ## Problem 13: Monsoon reversal

Rule: monsoon winds reverse with the seasons. In summer the land
heats faster than the ocean, air flows onshore (from ocean to
land); in winter the land cools faster, and the flow reverses
offshore. We record the flow direction sign as +1 for onshore
and -1 for offshore, and the land minus ocean temperature
difference sign that drives it in the textbook model.
-/

inductive MonsoonSeason where
  | summer | winter
  deriving DecidableEq, Repr

/-- Wind direction sign for a season: +1 onshore in summer,
-1 offshore in winter. -/
def monsoonWindSign : MonsoonSeason → Int
  | .summer => 1
  | .winter => -1

/-- Land minus ocean temperature difference sign: positive in
summer when the land is warmer, negative in winter. -/
def landSeaDiffSign : MonsoonSeason → Int
  | .summer => 1
  | .winter => -1

theorem monsoon_summer_onshore : monsoonWindSign .summer = 1 := by rfl

theorem monsoon_winter_offshore : monsoonWindSign .winter = -1 := by rfl

/-- The monsoon reverses: the winter wind is the negative of
the summer wind. -/
theorem monsoon_reversal : monsoonWindSign .winter = -monsoonWindSign .summer := by rfl

theorem monsoon_wind_follows_land_sea_diff (s : MonsoonSeason) :
    monsoonWindSign s = landSeaDiffSign s := by
  cases s <;> rfl

theorem monsoon_signs_opposite :
    monsoonWindSign .summer + monsoonWindSign .winter = 0 := by rfl

/-- In both seasons the wind is nonzero: the monsoon always
blows, only its direction changes. -/
theorem monsoon_wind_nonzero (s : MonsoonSeason) : monsoonWindSign s ≠ 0 := by
  cases s <;> decide

/-! ## Problem 14: Storm track shift

Rule: under warming the midlatitude storm tracks shift poleward.
We record the storm track centre latitude in whole degrees:
a baseline of 45 degrees, shifting poleward by 2 degrees of
latitude for each degree of warming in the textbook model.
-/

/-- Baseline storm track centre latitude in degrees. -/
def stormTrackBaseLat : Nat := 45

/-- Poleward shift in degrees of latitude per degree of warming. -/
def stormTrackShiftPerDegree : Nat := 2

/-- Storm track centre latitude after `warming` degrees of warming. -/
def stormTrackLat (warming : Nat) : Nat :=
  stormTrackBaseLat + stormTrackShiftPerDegree * warming

theorem storm_track_no_warming : stormTrackLat 0 = 45 := by rfl

theorem storm_track_one_degree : stormTrackLat 1 = 47 := by rfl

theorem storm_track_two_degrees : stormTrackLat 2 = 49 := by rfl

/-- Warming always shifts the track poleward: the latitude never
falls as warming grows. -/
theorem storm_track_mono {a b : Nat} (h : a ≤ b) :
    stormTrackLat a ≤ stormTrackLat b := by
  unfold stormTrackLat stormTrackBaseLat stormTrackShiftPerDegree
  omega

/-- Any positive warming moves the track strictly poleward of
the baseline. -/
theorem storm_track_poleward {w : Nat} (hw : 0 < w) :
    stormTrackBaseLat < stormTrackLat w := by
  unfold stormTrackLat stormTrackBaseLat stormTrackShiftPerDegree
  omega

/-- Each extra degree of warming adds the same latitude step. -/
theorem storm_track_step (w : Nat) :
    stormTrackLat (w + 1) = stormTrackLat w + 2 := by
  unfold stormTrackLat stormTrackBaseLat stormTrackShiftPerDegree
  omega

/-! ## Problem 15: Humidity capacity with warming, Clausius-Clapeyron

Rule: the water vapour capacity of air rises with temperature
following the Clausius-Clapeyron relation, about 7 percent per
degree of warming near surface temperatures. We record the
capacity as a percentage index: 100 at the baseline temperature,
rising by 7 points for each degree of warming, the recorded
linear form of the 7 percent per degree rule.
-/

/-- Humidity capacity increase in percent per degree of warming. -/
def humidityCapacityRatePct : Nat := 7

/-- Humidity capacity index in percent after `warming` degrees:
100 at baseline, plus 7 per degree of warming. -/
def humidityCapacityPct (warming : Nat) : Nat :=
  100 + humidityCapacityRatePct * warming

theorem humidity_capacity_baseline : humidityCapacityPct 0 = 100 := by rfl

theorem humidity_capacity_one_degree : humidityCapacityPct 1 = 107 := by rfl

theorem humidity_capacity_two_degrees : humidityCapacityPct 2 = 114 := by rfl

/-- One degree of warming raises the capacity by exactly
7 percent of the baseline value: the Clausius-Clapeyron rate. -/
theorem humidity_capacity_cc_rate :
    humidityCapacityPct 1 - humidityCapacityPct 0 = 7 := by rfl

/-- Warmer air never holds less water: capacity is monotone. -/
theorem humidity_capacity_mono {a b : Nat} (h : a ≤ b) :
    humidityCapacityPct a ≤ humidityCapacityPct b := by
  unfold humidityCapacityPct humidityCapacityRatePct
  omega

/-- Any positive warming strictly raises the capacity. -/
theorem humidity_capacity_rises {w : Nat} (hw : 0 < w) :
    100 < humidityCapacityPct w := by
  unfold humidityCapacityPct humidityCapacityRatePct
  omega

/-- Each extra degree adds the same capacity step. -/
theorem humidity_capacity_step (w : Nat) :
    humidityCapacityPct (w + 1) = humidityCapacityPct w + 7 := by
  unfold humidityCapacityPct humidityCapacityRatePct
  omega

/-! ## Problem 16: Ocean heat uptake share

Rule: the ocean takes up the great majority of the excess heat
trapped by greenhouse warming, about 91 percent in the assessed
energy inventory, with the rest warming the land, melting ice,
and warming the air. We record the shares in whole percent:
ocean 91, land 5, ice 3, and air 1, summing to 100.
-/

/-- Ocean share of excess heat uptake, in percent. -/
def oceanHeatSharePct : Nat := 91

/-- Land share of excess heat uptake, in percent. -/
def landHeatSharePct : Nat := 5

/-- Ice share of excess heat uptake, in percent. -/
def iceHeatSharePct : Nat := 3

/-- Air share of excess heat uptake, in percent. -/
def airHeatSharePct : Nat := 1

/-- Ocean heat uptake in percent units for a total excess heat
recorded in whole units: 91 units of uptake per 100 of total. -/
def oceanHeatUptake (total : Nat) : Nat := oceanHeatSharePct * total

/-- Non-ocean heat uptake in percent units: the remaining 9. -/
def nonOceanHeatUptake (total : Nat) : Nat := 9 * total

theorem ocean_share_value : oceanHeatSharePct = 91 := by rfl

/-- The four shares account for all the excess heat. -/
theorem heat_shares_sum :
    oceanHeatSharePct + landHeatSharePct + iceHeatSharePct + airHeatSharePct
      = 100 := by rfl

/-- The ocean share is strictly larger than all other shares
combined. -/
theorem ocean_share_dominates :
    landHeatSharePct + iceHeatSharePct + airHeatSharePct < oceanHeatSharePct := by
  decide

theorem ocean_uptake_no_heat : oceanHeatUptake 0 = 0 := by rfl

theorem ocean_uptake_value : oceanHeatUptake 100 = 9100 := by rfl

/-- Ocean and non-ocean uptake together give the full total
in percent units. -/
theorem ocean_plus_non_ocean (total : Nat) :
    oceanHeatUptake total + nonOceanHeatUptake total = 100 * total := by
  unfold oceanHeatUptake nonOceanHeatUptake oceanHeatSharePct
  omega

/-- More total excess heat never means less ocean uptake. -/
theorem ocean_uptake_mono {a b : Nat} (h : a ≤ b) :
    oceanHeatUptake a ≤ oceanHeatUptake b := by
  unfold oceanHeatUptake oceanHeatSharePct
  omega

/-! ## Problem 17: Thermohaline circulation path

Rule: the thermohaline circulation is a closed overturning loop.
Surface water sinks in the North Atlantic, forming deep water,
flows south at depth through the Atlantic, upwells in the
Southern Ocean, and returns at the surface through the Pacific.
We record the four textbook stations in loop order, with an
order index 0 to 3, a depth in kilometres (deep on the sinking
and deep flow legs, surface on the upwelling and return legs),
and the next station on the loop, which wraps back to the start.
-/

inductive ThermoStation where
  | northAtlantic | atlanticDeep | southernOcean | pacificSurface
  deriving DecidableEq, Repr

/-- Position of a station on the circulation loop, starting at 0. -/
def stationIndex : ThermoStation → Nat
  | .northAtlantic => 0
  | .atlanticDeep => 1
  | .southernOcean => 2
  | .pacificSurface => 3

/-- Depth of a station in kilometres, textbook values: the
sinking and deep flow legs run at 3 km, the upwelled and
returning water runs at the surface. -/
def stationDepthKm : ThermoStation → Nat
  | .northAtlantic => 3
  | .atlanticDeep => 3
  | .southernOcean => 0
  | .pacificSurface => 0

/-- The next station on the loop: deep water formed in the North
Atlantic flows south, upwells in the Southern Ocean, returns at
the surface through the Pacific, and sinks again. -/
def nextStation : ThermoStation → ThermoStation
  | .northAtlantic => .atlanticDeep
  | .atlanticDeep => .southernOcean
  | .southernOcean => .pacificSurface
  | .pacificSurface => .northAtlantic

theorem thermo_sinks_in_north_atlantic :
    stationDepthKm .northAtlantic = 3 ∧ stationIndex .northAtlantic = 0 := by
  exact ⟨by rfl, by rfl⟩

theorem thermo_path_order :
    stationIndex .northAtlantic < stationIndex .atlanticDeep ∧
    stationIndex .atlanticDeep < stationIndex .southernOcean ∧
    stationIndex .southernOcean < stationIndex .pacificSurface := by
  exact ⟨by decide, by decide, by decide⟩

/-- Each step along the loop, before the wrap, advances the
order index by exactly one. -/
theorem thermo_next_advances (s : ThermoStation)
    (h : s ≠ .pacificSurface) :
    stationIndex (nextStation s) = stationIndex s + 1 := by
  cases s <;> simp_all [nextStation, stationIndex]

/-- The deep legs run strictly deeper than the surface legs. -/
theorem thermo_deep_above_surface :
    stationDepthKm .southernOcean < stationDepthKm .atlanticDeep ∧
    stationDepthKm .pacificSurface < stationDepthKm .northAtlantic := by
  exact ⟨by decide, by decide⟩

/-- Upwelling: the step from the deep Atlantic leg to the
Southern Ocean rises from 3 km to the surface. -/
theorem thermo_upwells_in_southern_ocean :
    nextStation .atlanticDeep = .southernOcean ∧
    stationDepthKm (nextStation .atlanticDeep) = 0 := by
  exact ⟨by rfl, by rfl⟩

/-- The loop is closed: four steps from any station return to
that station. -/
theorem thermo_loop_closed (s : ThermoStation) :
    nextStation (nextStation (nextStation (nextStation s))) = s := by
  cases s <;> rfl

/-! ## Problem 18: Sea ice albedo loop

Rule: sea ice is bright and open water is dark. Ice cover sets
the surface albedo: full ice cover gives an albedo of about
60 percent, open water about 10 percent. Melting ice lowers
the albedo, so more sunlight is absorbed, which warms the
surface and melts more ice: the loop is amplifying.
We record albedo in tenths of a percent, as a linear mix
between open water (100) and full ice (600): each point of
ice cover adds 5 tenths. Absorbed sunlight is recorded in
the same tenths, as 1000 minus the albedo.
-/

/-- Albedo in tenths of a percent for an ice cover in percent:
100 for open water, plus 5 per point of ice cover. -/
def iceAlbedoTenths (icePct : Nat) : Nat := 100 + 5 * icePct

/-- Absorbed sunlight in tenths of a percent for an ice cover
in percent: what is not reflected is absorbed. -/
def iceAbsorbedTenths (icePct : Nat) : Nat := 1000 - iceAlbedoTenths icePct

/-- One melt step: a warming step that removes 10 points of
ice cover. -/
def meltStep (icePct : Nat) : Nat := icePct - 10

theorem ice_albedo_open_water : iceAlbedoTenths 0 = 100 := by rfl

theorem ice_albedo_full_ice : iceAlbedoTenths 100 = 600 := by rfl

theorem ice_absorbed_open_water : iceAbsorbedTenths 0 = 900 := by rfl

theorem ice_absorbed_full_ice : iceAbsorbedTenths 100 = 400 := by rfl

/-- More ice cover never lowers the albedo. -/
theorem ice_albedo_mono {a b : Nat} (h : a ≤ b) :
    iceAlbedoTenths a ≤ iceAlbedoTenths b := by
  unfold iceAlbedoTenths
  omega

/-- More ice cover never raises absorption, for covers of at
most 100 percent. -/
theorem ice_absorbed_antitone {a b : Nat} (ha : a ≤ 100) (hb : b ≤ 100)
    (h : a ≤ b) : iceAbsorbedTenths b ≤ iceAbsorbedTenths a := by
  unfold iceAbsorbedTenths iceAlbedoTenths
  omega

/-- One melt step from a cover of at least 10 percent drops
the albedo by exactly 50 tenths (5 percent). -/
theorem melt_step_albedo_drop {ice : Nat} (h : 10 ≤ ice) :
    iceAlbedoTenths (meltStep ice) = iceAlbedoTenths ice - 50 := by
  unfold meltStep iceAlbedoTenths
  omega

/-- One melt step strictly raises absorption, for a cover
between 10 and 100 percent: the loop amplifies. -/
theorem melt_step_absorption_rises {ice : Nat}
    (hlo : 10 ≤ ice) (hhi : ice ≤ 100) :
    iceAbsorbedTenths ice < iceAbsorbedTenths (meltStep ice) := by
  unfold iceAbsorbedTenths meltStep iceAlbedoTenths
  omega

/-- Melting all the ice more than doubles absorption: open
water absorbs 900 tenths against 400 under full ice. -/
theorem ice_loop_amplifies : 2 * iceAbsorbedTenths 100 < iceAbsorbedTenths 0 := by
  decide

/-! ## Problem 19: Ice sheet mass balance

Rule: an ice sheet gains mass from snowfall accumulation and
loses mass by surface melt (ablation) and by calving of ice
into the ocean. The mass balance is accumulation minus
ablation minus calving, in the same mass units. A zero balance
is a sheet in equilibrium, a negative balance is a shrinking
sheet, and a shrinking sheet adds water to the ocean, raising
sea level. We record the balance as a signed value so losses
below zero are representable.
-/

/-- Mass balance of an ice sheet: accumulation minus ablation
minus calving, as a signed value in mass units. -/
def massBalance (accumulation ablation calving : Nat) : Int :=
  (accumulation : Int) - (ablation : Int) - (calving : Int)

/-- Total mass loss of an ice sheet: ablation plus calving. -/
def totalOutflow (ablation calving : Nat) : Nat := ablation + calving

/-- Sea level contribution in tenths of a millimetre for a
mass balance: each unit of net loss adds one tenth, each unit
of net gain removes one tenth, a balanced sheet adds nothing. -/
def seaLevelFromBalance (balance : Int) : Int := -balance

theorem mass_balance_balanced_example : massBalance 500 300 200 = 0 := by
  unfold massBalance
  rfl

theorem mass_balance_loss_example : massBalance 400 300 200 = -100 := by
  unfold massBalance
  rfl

theorem mass_balance_gain_example : massBalance 600 300 200 = 100 := by
  unfold massBalance
  rfl

/-- Balance plus total outflow recovers the accumulation:
nothing is created or lost in the accounting. -/
theorem mass_balance_accounting (acc abl calv : Nat) :
    massBalance acc abl calv + (totalOutflow abl calv : Int)
      = (acc : Int) := by
  unfold massBalance totalOutflow
  omega

/-- The sheet loses mass exactly when outflow exceeds
accumulation. -/
theorem mass_balance_negative_iff (acc abl calv : Nat) :
    massBalance acc abl calv < 0 ↔ acc < totalOutflow abl calv := by
  unfold massBalance totalOutflow
  omega

/-- More accumulation never lowers the balance, with the
losses held fixed. -/
theorem mass_balance_mono_acc {a b abl calv : Nat} (h : a ≤ b) :
    massBalance a abl calv ≤ massBalance b abl calv := by
  unfold massBalance
  omega

/-- A shrinking sheet raises sea level, a growing sheet
lowers it, and a balanced sheet leaves it unchanged. -/
theorem sea_level_from_loss : seaLevelFromBalance (massBalance 400 300 200) = 100 := by
  unfold seaLevelFromBalance massBalance
  rfl

theorem sea_level_signs :
    0 < seaLevelFromBalance (-100 : Int) ∧
    seaLevelFromBalance (100 : Int) < 0 ∧
    seaLevelFromBalance (0 : Int) = 0 := by
  unfold seaLevelFromBalance
  omega

/-! ## Problem 20: Sea level from thermal expansion

Rule: seawater expands as it warms, so warming the ocean
raises sea level even with no added water (the thermosteric
effect). For a reference water column 1000 metres deep, the
thermal expansion coefficient of seawater gives a rise of
about 200 millimetres per degree of warming. We record the
warming in tenths of a degree and the rise in tenths of a
millimetre, so each tenth of a degree adds 200 tenths of a
millimetre (20 millimetres) of rise for the reference column.
-/

/-- Steric sea level rise in tenths of a millimetre per tenth
of a degree of warming, for the 1000 metre reference column. -/
def stericRisePerTenthDegree : Nat := 200

/-- Steric sea level rise in tenths of a millimetre after a
warming recorded in tenths of a degree. -/
def stericRiseTenthsMm (warmingTenths : Nat) : Nat :=
  stericRisePerTenthDegree * warmingTenths

theorem steric_rise_no_warming : stericRiseTenthsMm 0 = 0 := by rfl

theorem steric_rise_one_tenth : stericRiseTenthsMm 1 = 200 := by rfl

/-- One full degree of warming raises sea level by 2000
tenths of a millimetre, that is 200 millimetres. -/
theorem steric_rise_one_degree : stericRiseTenthsMm 10 = 2000 := by rfl

/-- Any positive warming gives a positive steric rise:
warming the ocean always raises sea level by expansion. -/
theorem steric_rise_pos {w : Nat} (hw : 0 < w) : 0 < stericRiseTenthsMm w := by
  unfold stericRiseTenthsMm stericRisePerTenthDegree
  omega

/-- More warming never gives less steric rise. -/
theorem steric_rise_mono {a b : Nat} (h : a ≤ b) :
    stericRiseTenthsMm a ≤ stericRiseTenthsMm b := by
  unfold stericRiseTenthsMm stericRisePerTenthDegree
  omega

/-- Each extra tenth of a degree adds the same rise step. -/
theorem steric_rise_step (w : Nat) :
    stericRiseTenthsMm (w + 1) = stericRiseTenthsMm w + 200 := by
  unfold stericRiseTenthsMm stericRisePerTenthDegree
  omega

/-- Doubling the warming doubles the steric rise. -/
theorem steric_rise_doubling (w : Nat) :
    stericRiseTenthsMm (2 * w) = 2 * stericRiseTenthsMm w := by
  unfold stericRiseTenthsMm stericRisePerTenthDegree
  omega

end ClimateScience.Core
