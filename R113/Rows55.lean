import Range
namespace Support113
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem row528000 : Holds 528000 192 := build (s:=528000) (n:=192) (by decide +kernel)
theorem row528192 : Holds 528192 192 := build (s:=528192) (n:=192) (by decide +kernel)
theorem row528384 : Holds 528384 192 := build (s:=528384) (n:=192) (by decide +kernel)
theorem row528576 : Holds 528576 192 := build (s:=528576) (n:=192) (by decide +kernel)
theorem row528768 : Holds 528768 192 := build (s:=528768) (n:=192) (by decide +kernel)
theorem row528960 : Holds 528960 192 := build (s:=528960) (n:=192) (by decide +kernel)
theorem row529152 : Holds 529152 192 := build (s:=529152) (n:=192) (by decide +kernel)
theorem row529344 : Holds 529344 192 := build (s:=529344) (n:=192) (by decide +kernel)
theorem row529536 : Holds 529536 192 := build (s:=529536) (n:=192) (by decide +kernel)
theorem row529728 : Holds 529728 192 := build (s:=529728) (n:=192) (by decide +kernel)
theorem row529920 : Holds 529920 192 := build (s:=529920) (n:=192) (by decide +kernel)
theorem row530112 : Holds 530112 192 := build (s:=530112) (n:=192) (by decide +kernel)
theorem row530304 : Holds 530304 192 := build (s:=530304) (n:=192) (by decide +kernel)
theorem row530496 : Holds 530496 192 := build (s:=530496) (n:=192) (by decide +kernel)
theorem row530688 : Holds 530688 192 := build (s:=530688) (n:=192) (by decide +kernel)
theorem row530880 : Holds 530880 192 := build (s:=530880) (n:=192) (by decide +kernel)
theorem row531072 : Holds 531072 192 := build (s:=531072) (n:=192) (by decide +kernel)
theorem row531264 : Holds 531264 177 := build (s:=531264) (n:=177) (by decide +kernel)
theorem Rows55 : Holds 528000 3441 := (join (join (join (join row528000 row528192) (join row528384 row528576)) (join (join row528768 row528960) (join row529152 (join row529344 row529536)))) (join (join (join row529728 row529920) (join row530112 row530304)) (join (join row530496 row530688) (join row530880 (join row531072 row531264)))))
end Support113
